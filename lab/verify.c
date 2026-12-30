/*
 * verify.c — verifica della congettura di Collatz su un intervallo [2, N).
 *
 * Mappa accelerata T(n) = n/2 (n pari), (3n+1)/2 (n dispari).
 * Si verifica che ogni n >= 2 abbia tempo di arresto finito: esiste j con
 * T^j(n) < n. Per induzione forte questo implica che ogni n < N arriva a 1.
 *
 * Setaccio modulo 2^k (Terras): per n = 2^k m + r e j <= k vale
 *     T^j(n) = 3^{s_j} 2^{k-j} m + T^j(r),
 * dove s_j = numero di passi dispari tra i primi j di r. La classe r è
 * eliminata se esiste j <= k con 3^{s_j} < 2^j e
 *     T^j(r) - r < 2^{k-j} (2^j - 3^{s_j}),
 * condizione che garantisce T^j(n) < n per ogni m >= 1.
 * Le classi sopravvissute vengono verificate partendo da T^k(n), calcolato
 * in O(1) come 3^{s_k} m + T^k(r).
 *
 * Il blocco m = 0 (n < 2^k) è verificato per forza bruta.
 *
 * Uso: ./verify k log2N [threads]
 */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;

static const u128 OVF_LIMIT = (((u128)1) << 126); /* 3x+1 non supera 2^128 */

typedef struct {
    uint64_t r;     /* residuo mod 2^k */
    uint64_t tkr;   /* T^k(r) */
    uint32_t s;     /* passi dispari tra i primi k */
} survivor_t;

static survivor_t *surv = NULL;
static size_t nsurv = 0, capsurv = 0;
static int K;

static uint64_t pow3[64];

static void push_survivor(uint64_t r, uint64_t tkr, uint32_t s) {
    if (nsurv == capsurv) {
        capsurv = capsurv ? 2 * capsurv : 1 << 16;
        surv = realloc(surv, capsurv * sizeof *surv);
        if (!surv) { perror("realloc"); exit(1); }
    }
    surv[nsurv++] = (survivor_t){ r, tkr, s };
}

/*
 * DFS sui bit di r. Stato al livello j: r < 2^j noto, tj = T^j(r_full) per
 * ogni estensione r_full ≡ r mod 2^j, cioè T^j(2^j q + r) = 3^s q + tj.
 * Il bit successivo b fissa la parità di 3^s q + tj tramite q mod 2.
 * Per la condizione di eliminazione serve T^j(r_full) = 3^s q + tj con
 * r_full < 2^k: usiamo il caso peggiore lavorando ricorsivamente fino a k
 * e controllando la condizione solo con il residuo completo.
 */
static void sieve_rec(int j, uint64_t r, u128 tj, uint32_t s,
                      int killed_hint) {
    (void)killed_hint;
    if (j == K) {
        /* r completo: ricalcola la traiettoria e controlla l'eliminazione */
        u128 t = r;
        uint32_t sj = 0;
        for (int i = 1; i <= K; i++) {
            if (t & 1) { t = (3 * t + 1) >> 1; sj++; }
            else t >>= 1;
            /* 3^{sj} < 2^i ? */
            if (sj < 64 && (u128)pow3[sj] < (((u128)1) << i)) {
                u128 lhs_pos = t > r ? t - r : 0;
                u128 rhs = (((u128)1) << (K - i)) *
                           ((((u128)1) << i) - (u128)pow3[sj]);
                if (t <= r || lhs_pos < rhs) return; /* eliminata */
            }
        }
        push_survivor(r, (uint64_t)tj, s);
        return;
    }
    /* figlio con bit j = 0 e bit j = 1: T^j(2^{j+1} q' + r + b 2^j) =
       3^s (2q' + b) + tj; la parità dipende da b*3^s + tj, cioè b + tj mod 2 */
    for (uint64_t b = 0; b < 2; b++) {
        uint64_t rr = r | (b << j);
        u128 val = (u128)b * pow3[s] + tj;  /* = T^j(rr) con q'=0 */
        u128 nt;
        uint32_t ns = s;
        if (val & 1) { nt = (3 * val + 1) >> 1; ns++; }
        else nt = val >> 1;
        /* potatura: se già al livello j+1 la classe è eliminata per ogni
           estensione, evita di scendere. 3^{ns} < 2^{j+1} e
           nt - rr < 2^{k-j-1}(2^{j+1} - 3^{ns}) per ogni r_full >= rr:
           il lato sinistro cresce con r_full solo tramite 3^{ns} q, mentre
           r_full cresce di 2^{j+1} q, quindi basta controllare rr. */
        if ((u128)pow3[ns] < (((u128)1) << (j + 1))) {
            u128 lhs = nt > rr ? nt - rr : 0;
            u128 rhs = (((u128)1) << (K - j - 1)) *
                       ((((u128)1) << (j + 1)) - (u128)pow3[ns]);
            if (nt <= rr || lhs < rhs) continue;
        }
        sieve_rec(j + 1, rr, nt, ns, 0);
    }
}

/* ---- verifica ---- */

typedef struct {
    uint64_t m_lo, m_hi;      /* blocchi [m_lo, m_hi) */
    uint64_t checked;
    u128 max_peak;
    u128 max_peak_n;
    uint64_t max_steps;
    u128 max_steps_n;
    int overflow;
    u128 overflow_n;
} job_t;

static inline int descend(u128 n, u128 t, uint64_t steps0, job_t *jb) {
    uint64_t steps = steps0;
    u128 peak = t > n ? t : n;
    while (t >= n) {
        if (t > OVF_LIMIT) { jb->overflow = 1; jb->overflow_n = n; return 0; }
        if (t & 1) t = (3 * t + 1) >> 1; else t >>= 1;
        steps++;
        if (t > peak) peak = t;
    }
    if (peak > jb->max_peak) { jb->max_peak = peak; jb->max_peak_n = n; }
    if (steps > jb->max_steps) { jb->max_steps = steps; jb->max_steps_n = n; }
    return 1;
}

static void *worker(void *arg) {
    job_t *jb = arg;
    for (uint64_t m = jb->m_lo; m < jb->m_hi; m++) {
        u128 base = ((u128)m) << K;
        for (size_t i = 0; i < nsurv; i++) {
            const survivor_t *sv = &surv[i];
            u128 n = base | sv->r;
            u128 t = (u128)pow3[sv->s] * m + sv->tkr;
            /* picco tracciato dal passo k alla prima discesa */
            descend(n, t, K, jb);
            jb->checked++;
            if (jb->overflow) return NULL;
        }
    }
    return NULL;
}

static void print_u128(u128 x) {
    char buf[64]; int i = 63; buf[i] = 0;
    if (x == 0) { putchar('0'); return; }
    while (x) { buf[--i] = '0' + (int)(x % 10); x /= 10; }
    fputs(buf + i, stdout);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "uso: %s k log2N [threads]\n", argv[0]);
        return 1;
    }
    K = atoi(argv[1]);
    int L = atoi(argv[2]);
    int nth = argc > 3 ? atoi(argv[3]) : 8;
    if (K < 1 || K > 40 || L < K || L > 100) {
        fprintf(stderr, "parametri non validi (1<=k<=40, k<=log2N<=100)\n");
        return 1;
    }
    pow3[0] = 1;
    for (int i = 1; i < 41; i++) pow3[i] = pow3[i - 1] * 3;
    for (int i = 41; i < 64; i++) pow3[i] = 0; /* mai usati: s <= k <= 40 */

    struct timespec t0, t1, t2;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    sieve_rec(0, 0, 0, 0, 0);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ts = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("setaccio k=%d: %zu sopravvissuti su 2^%d (%.4f%%), %.2fs\n",
           K, nsurv, K, 100.0 * nsurv / (double)(1ULL << K), ts);

    /* blocco m = 0: forza bruta su [2, 2^k) */
    job_t j0 = {0};
    for (uint64_t n = 2; n < (1ULL << K); n++) {
        if (!descend(n, n, 0, &j0)) break;
        j0.checked++;
    }
    if (j0.overflow) { printf("OVERFLOW a n piccolo?!\n"); return 2; }

    uint64_t M = 1ULL << (L - K); /* blocchi m in [1, M) */
    job_t *jobs = calloc(nth, sizeof *jobs);
    pthread_t *th = calloc(nth, sizeof *th);
    uint64_t per = (M - 1 + nth - 1) / nth;
    for (int i = 0; i < nth; i++) {
        jobs[i].m_lo = 1 + i * per;
        jobs[i].m_hi = jobs[i].m_lo + per;
        if (jobs[i].m_lo > M) jobs[i].m_lo = M;
        if (jobs[i].m_hi > M) jobs[i].m_hi = M;
        pthread_create(&th[i], NULL, worker, &jobs[i]);
    }
    job_t tot = j0;
    for (int i = 0; i < nth; i++) {
        pthread_join(th[i], NULL);
        tot.checked += jobs[i].checked;
        if (jobs[i].overflow) { tot.overflow = 1; tot.overflow_n = jobs[i].overflow_n; }
        if (jobs[i].max_peak > tot.max_peak) { tot.max_peak = jobs[i].max_peak; tot.max_peak_n = jobs[i].max_peak_n; }
        if (jobs[i].max_steps > tot.max_steps) { tot.max_steps = jobs[i].max_steps; tot.max_steps_n = jobs[i].max_steps_n; }
    }
    clock_gettime(CLOCK_MONOTONIC, &t2);
    double tv = (t2.tv_sec - t1.tv_sec) + 1e-9 * (t2.tv_nsec - t1.tv_nsec);

    if (tot.overflow) {
        printf("ATTENZIONE: overflow a n = "); print_u128(tot.overflow_n);
        printf(" — verifica NON completa\n");
        return 2;
    }
    printf("verificati tutti gli n in [2, 2^%d): %llu controlli espliciti, %.2fs (%.3g n/s)\n",
           L, (unsigned long long)tot.checked, tv, (double)(((u128)1) << L) / tv);
    printf("tempo di arresto massimo (passi di T, record A060412): %llu a n = ",
           (unsigned long long)tot.max_steps);
    print_u128(tot.max_steps_n); putchar('\n');
    printf("picco massimo prima della prima discesa sotto n: "); print_u128(tot.max_peak);
    printf(" (n = "); print_u128(tot.max_peak_n); printf(")\n");
    return 0;
}
