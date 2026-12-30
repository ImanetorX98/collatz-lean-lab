# Congettura di Terras sul tempo di arresto del coefficiente (CST)

Nota del 10 dicembre 2026.

## Enunciato

Sia \(T\) la mappa accelerata. Per \(j\ge1\) si scrive \(T^j(n)=C_j(n)\,n+E_j(n)\), con \(C_j(n)=3^{q}/2^{j}\), dove \(q\) è il numero di termini dispari tra \(n,\dots,T^{j-1}(n)\), e \(E_j(n)\ge0\).

- **Tempo di arresto**: \(t(n)=\min\{j: T^j(n)<n\}\).
- **Tempo di arresto del coefficiente**: \(\tau(n)=\min\{j: C_j(n)<1\}\).

Vale sempre \(\tau(n)\le t(n)\). La **congettura CST** (Terras 1976) afferma \(t(n)=\tau(n)\) per ogni \(n\ge2\). Implica l'assenza di cicli non banali.

## Stato dell'arte

| Risultato | Fonte |
|---|---|
| CST per \(n\le 250\,000\) | Terras 1976 |
| Verifica fino a \(n\le1\,150\,000\); nel §7 il valore 105 000 è un limite *condizionale* legato alla lunghezza dei cicli, per la mappa non accelerata (non è una soglia su \(\tau\) per la mappa \(T\), quindi non è confrontabile direttamente con la nostra) | Garner 1981, Proc. AMS 82 (doi:10.1090/S0002-9939-1981-0603593-2). La sintesi di Lagarias (bibl. I, n. 71) lo descrive come «\(\kappa(n)<105\,000\Rightarrow\kappa(n)\le\sigma(n)\)» |
| CST per \(2\le n\le 2{,}8\cdot10^{19}\) (Corollario 5.4) | Rozier, Terracol, *Paradoxical behavior in Collatz sequences*, arXiv:2502.00948, Discrete Math. (2026) |
| Nessuna sequenza paradossale con \(93\le j\le301\,993\) (Teorema 5.3) | stessi autori |

## Osservazione (non trovata pubblicata)

**Proposizione.** La congettura CST vale per ogni \(n\ge2\) con \(\tau(n)<10\,439\,860\,591\).

*Dimostrazione.* Sia \(n\) un controesempio e \(j=\tau(n)\), quindi \(t(n)>j\) e \(T^j(n)\ge n\): la sequenza \(\Omega_j(n)\) è paradossale (Rozier–Terracol, Def. 1.1).

1. Per \(i<j\) vale \(C_i(n)\ge1\), quindi \(T^i(n)=C_i n+E_i\ge n\). Tutti i termini dispari di \(\Omega_{j-1}(n)\) sono \(\ge n\), e dunque la loro media armonica soddisfa \(h\ge n\).
2. Corollario 4.4 di Rozier–Terracol: \(h\le H(j):=1/(2^{j/q^*}-3)\), con \(q^*=\lfloor j\log2/\log3\rfloor\).
3. Corollario 5.4: \(n>2{,}8\cdot10^{19}\). Quindi \(H(j)>2{,}8\cdot10^{19}\).
4. Per il punto 3 e la disuguaglianza dimostrata in Lean (`key_inequality`, che usa il minimo \(n\) al posto della media armonica), \(\log_23<j/q\le\log_2(3+1/n)<\log_23+\varepsilon\), con \(\varepsilon=\log_2(1+1/(3N))\) e \(N=2{,}8\cdot10^{19}\); inoltre \(q>0\). Il certificato di Farey (sezione sotto) dà frazioni vicine \(a/b<\log_23\) e \(c/d>\log_23+\varepsilon\), con \(bc-ad=1\). Ogni \(p/q\) strettamente compresa tra le due, anche non ridotta, si scrive \(p=au+cv\) con \(u=cq-dp\ge1\) e \(v=bp-aq\ge1\) interi. Quindi \(j=p\ge a+c=10\,439\,860\,591\). \(\square\)

**Controllo del calcolo.** Con lo stesso codice e la soglia \(m_1=23\,035\,537\,407\) si ottiene esattamente \(j_1=301\,994\), come nel Teorema 5.3 di Rozier–Terracol. (Il confronto con il 105 000 di Garner, fatto in una prima versione di questa nota, era improprio: la mappa e la grandezza misurata sono diverse. Segnalato dall'audit di Codex del 10 dicembre 2026.)

**Portata.** È un corollario immediato dei loro risultati: un'osservazione da nota breve, non un teorema profondo. Per spingere oltre servirebbe una delle due cose seguenti:
- estendere la verifica diretta di CST oltre \(2{,}8\cdot10^{19}\). Richiede i record di ritardo o di tempo di arresto oltre quel limite: i *glide records* di Roosendaal sono completi solo fino a circa \(2^{60}\), e Bařina non li calcola;
- dimostrare \(h\ge c\,n\) con \(c>7{,}75\) per un controesempio: la soglia salirebbe a \(j=114\,208\,327\,604\). Superare anche quella richiederebbe \(c\approx156\). Vedi l'analisi sotto.

## Audit

Audit indipendente di Codex (10 dicembre 2026), in sola lettura. Verdetto: **corretta con riserve**. Confermati la soglia, gli enunciati Lean (compilazione e assiomi), il certificato (con una verifica indipendente a frazioni esatte) e l'uso del Corollario 5.4. Le riserve, tutte corrette: il confronto improprio con Garner; un caso limite di `soglia(N)` per \(N\) piccolo (ora c'è un controllo esplicito); la dimostrazione discorsiva del punto 4, ora riscritta tramite il certificato di Farey. Resta da dichiarare che la verifica fino a \(2{,}8\cdot10^{19}\) poggia sui dati di Rozier–Terracol, Oliveira e Silva e Roosendaal.

## Certificato rigoroso e formalizzazione

**Parte numerica, certificata** ([cst_soglia.py](../lab/cst_soglia.py), aritmetica a intervalli con 120 cifre). Con \(N=2{,}8\cdot10^{19}\) e \(\varepsilon=\log_2(1+1/(3N))\):
\[
\frac{9\,809\,721\,694}{6\,189\,245\,291}<\log_23,\qquad \frac{630\,138\,897}{397\,573\,379}>\log_23+\varepsilon,\qquad bc-ad=1 .
\]
Per il lemma di Farey, ogni frazione strettamente compresa tra due frazioni vicine ha numeratore \(\ge a+c=10\,439\,860\,591\). Lo stesso script riproduce il 301 994 di Rozier–Terracol.

**Parte logica, in Lean** ([CST.lean](../lean/CollatzLean/CST.lean), senza `sorry`):
- `key_inequality`: se \(T^i(n)\ge n\) per ogni \(i\le j\), allora \(2^j n^q\le(3n+1)^q\);
- `cst_counterexample_bound`: un controesempio con \(\tau(n)=j\) soddisfa \(3^q<2^j\) e \(2^jn^q\le(3n+1)^q\), cioè \(\log_23<j/q\le\log_2(3+1/n)\).

**Aggiornamento del 31 dicembre 2026.** Anche il certificato di Farey è in Lean ([CSTThreshold.lean](../lean/CollatzLean/CSTThreshold.lean)): limiti razionali su \(\log2\) e \(\log\frac32\) a 22 cifre dalla serie di Mathlib (75 e 48 termini), `two_pow_a_lt`, `pow_c_gt`, lemma di Farey sugli interi, `cst_threshold` e `cst_of_small_tau`. Resta fuori solo il Corollario 5.4 di Rozier–Terracol, che entra come ipotesi esplicita. Assiomi: solo `propext`, `Classical.choice`, `Quot.sound`.

## Come migliorare: analisi

1. **Con dati di verifica.** Se il tempo di arresto massimo per \(n\le2^{71}\) fosse \(<10\,439\,860\,591\), la CST varrebbe fino a \(2^{71}\). Un controesempio in \((2{,}8\cdot10^{19},2^{71}]\) avrebbe infatti \(\sigma(n)>\tau(n)\ge10\,439\,860\,591\). Lo stesso script darebbe allora \(\tau\ge114\,208\,327\,604\). I record noti sono dell'ordine di \(10^3\), ma servirebbe un dato certificato fino a \(2^{71}\): i *glide records* di Roosendaal sono completi solo fino a circa \(2^{60}\). Si può chiedere a Bařina se il suo programma registra il massimo numero di iterazioni.
2. **Solo con la teoria.** Basterebbe dimostrare \(h\ge c\,n\) con \(c>7{,}75\): la frazione \(10\,439\,860\,591/6\,586\,818\,670\) ha \(H\approx2{,}17\cdot10^{20}=7{,}75\,N\), e la soglia salterebbe a \(114\,208\,327\,604\). I vincoli sul solo cammino non bastano. Il cammino più basso possibile (parola di Christoffel, coefficiente in \([1,2)\) ai passi dispari) dà solo \(h\approx n/\!\int_0^12^{-x}dx\approx1{,}39\,n\). Servirebbe informazione aritmetica: un \(n<2^{68}\) dovrebbe restare in \([n,\approx3n]\) per \(10^{10}\) passi. Non vedo come escluderlo senza dati.
