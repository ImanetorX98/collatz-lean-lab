# Ricongiungimenti di orbite: cosa è già in letteratura

Ricerca del 10 dicembre 2026. Domanda: i criteri di [ricongiungimenti.md](ricongiungimenti.md) e i conteggi di [esperimenti-ricongiungimenti.md](esperimenti-ricongiungimenti.md) sono già noti?

**Risposta breve.** Sì, quasi tutto. Sono noti il criterio generale, il ricongiungimento allo stesso passo, il predecessore e i ricongiungimenti misti con \(j<i\). Restano solo due contributi marginali che non ho trovato pubblicati: la ricerca *esaustiva* dei certificati misti e la combinazione 2-adica × 3-adica a \(B\ge4\). Il guadagno di entrambi è piccolo.

## Fonti per tipo di certificato

| Certificato | Dove si trova |
|---|---|
| Discesa (\(j=0\)) | Terras 1976, Everett 1977; crivello \(2^k\) in tutte le verifiche (Oliveira e Silva, Honda–Ito–Nakano, Bařina 2021 e 2025). |
| Stesso passo (\(j=i\)) | Bařina 2025, §3.3: il crivello \(2^k\) esclude chi «join[s] the path of a lower number in k steps». |
| Predecessore (\(i=0\)) | Bařina 2025, §3.2, «3^k sieve» (Tabella 1: 33,33% a \(3^1\), 44,44% a \(3^2,3^3\), 45,68% a \(3^4\)). Angeltveit 2026, Lemma 2.6, «mod 9 Preimage Sieve», con \(T^3((8n-5)/9)=n\) per \(n\equiv4\pmod9\). Angeltveit osserva che il modulo 27 non aggiunge nulla e il modulo 81 aggiunge un solo caso: coincide con i nostri valori a \(K\le2\). |
| Misti, \(j<i\), in generale (prima fonte trovata) | Hercher 2018, *Die Wurzel* 6–7/2018, p. 6–7: ricerca «intensiva» di predecessori minori nel crivello di verifica, es. \(T^6(64a+15)=T^5(32a+7)\); a profondità 32 le classi scendono da circa 41 a circa 24 milioni. Nella stessa sede (p. 11–12) gli stessi ricongiungimenti sono usati per i cicli: ogni predecessore minore di un elemento del ciclo o dei suoi successori deve superare il limite di verifica. |
| Misti, \(j<i\), un passo all'indietro | Angeltveit 2026, Lemma 2.7, «Path-Merging Sieve»: se \(m=T^k(n)\equiv2\pmod3\) e \((2m-1)/3<n\), l'orbita di \(n\) si ricongiunge con un numero minore. |
| Misti, \(j<i\), blocco dispari + due pari | Hercher 2023 (J. Integer Seq. 26, Art. 23.3.5), Lemma 9; Angeltveit 2026, «Odd-Even-Even Sieve». |
| Misti, cammini all'indietro più lunghi | Angeltveit 2026, §2.3: versioni per \(m\equiv4\), \(m\equiv8\pmod9\) e «more generally … whenever \(m\equiv-1\pmod{3^k}\)», citate ma non implementate perché «less effective». |
| Famiglie esplicite di coalescenze | Cadogan (1984, 1991, 1996): \(f^{(3)}(4x+1)=f(x)\). Cadogan 2003: 16k+13 e 3k+4. Cadogan 2000: equivalenza per coalescenza, congettura \(9n+4\sim3n+1\). Garner 1985 e Wu–Huang 2001: coppie consecutive. |
| Classi del minimo controesempio | Filipponi 1991: il minimo controesempio sta in una di 10 classi modulo 96 (bibliografia di Lagarias I, n. 61). |

## Confronti numerici

- **Filipponi 1991.** Il nostro cercatore a \(K=5\), \(B=1\) lascia 8 classi modulo 96: \(\{7,15,27,31,39,63,79,91\}\). È un sottoinsieme delle sue 10. Le due in più, 43 e 75, sono già escluse dalla semplice discesa, per esempio \(T^5(96q+43)=81q+37\).
- **Angeltveit 2026.** Ho implementato le sue regole su classi modulo \(2^K\) ([confronto_angeltveit.py](../lab/confronto_angeltveit.py)):

  | \(K\) | dopo discesa | aperte (Angeltveit) | aperte (ricerca esaustiva) | escluse solo dall'esaustiva |
  |---:|---:|---:|---:|---:|
  | 8 | 19 | 16 | 16 | 0 |
  | 12 | 226 | 144 | 144 | 0 |
  | 16 | 2.114 | 1.370 | 1.363 | 7 |
  | 20 | 27.328 | 16.264 | 15.870 | 394 (2,4%) |

  Le regole di Angeltveit sono contenute nella ricerca esaustiva: nessuna classe è esclusa solo da loro. Le classi in più usano cammini all'indietro di 2–8 passi o più, cioè proprio le varianti che lui scarta come poco efficaci.
- **Repository [1337isnot1337/collatz](https://github.com/1337isnot1337/collatz)** (non peer-reviewed). Riporta 82 delle 226 classi a profondità 12 coperte dai «published merger criteria», e 720 classi candidate modulo 36.864 dopo il test modulo 9. Coincide esattamente con i nostri 144 aperti (\(226-82\)) e 720 a \(K=12\), \(B=2\).
- **Famiglia \(n\equiv-1\pmod{2^K}\).** Che sfugga a ogni crivello 2-adico è osservato anche in repository recenti, per esempio [Chessing234/collatz](https://github.com/Chessing234/collatz).

## Cosa resta, onestamente

1. **Ricerca esaustiva dei certificati misti.** Non l'ho trovata pubblicata come tale; Angeltveit la indica come estensione possibile. Il guadagno è piccolo (2,4% di classi in meno a \(K=20\) rispetto alle sue regole) e va contro il costo di calcolo.
2. **Combinazione 2-adica × 3-adica a \(B\ge4\).** A \(B=4\) si passa dal 45,68% di Bařina al 46,86% eliminato con \(K=10\). Anche qui l'effetto è piccolo.
3. **Formalizzazione.** Su [ccchallenge.org](https://ccchallenge.org) Hercher 2023 risulta «ready to audit». I lemmi di [Merge.lean](../lean/CollatzLean/Merge.lean) sono la base per verificare in Lean i lemmi di Hercher e Angeltveit. È il contributo più concreto tra quelli possibili.

Nessuno di questi punti avvicina una dimostrazione. A ogni profondità finita resta una quota positiva di classi aperte.

## Riferimenti

- C. Hercher, *Über die Länge nicht-trivialer Collatz-Zyklen*, Die Wurzel 6 e 7 (2018). PDF dell'autore: https://www.uni-flensburg.de/fileadmin/content/institute/mathematik/hercher/forschung/wurzel-artikel-collatz.pdf. In `Fonti/`.
- V. Angeltveit, *An improved algorithm for checking the Collatz conjecture for all n < 2^N*, arXiv:2602.10466 (2026). Codice: https://github.com/vigleik0/collatz. In `Fonti/`.
- D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*, J. Supercomput. 81:810 (2025). In `Fonti/`.
- C. Hercher, *There are no Collatz m-cycles with m ≤ 91*, J. Integer Seq. 26 (2023), Art. 23.3.5, Lemma 9. In `Fonti/`.
- C. C. Cadogan, *Trajectories in the 3x+1 problem*, J. Combin. Math. Combin. Comput. 44 (2003) 177–187. Riassunto in Lagarias, bibliografia II, n. 21.
- C. C. Cadogan, *The 3x+1 problem: towards a solution*, Caribbean J. Math. Comput. Sci. 10 (2000), paper 2; Lagarias, bibliografia II, n. 20.
- P. Filipponi, *On the 3n+1 problem: something old, something new*, Rend. Mat. Appl. (7) 11 (1991) 85–103; Lagarias, bibliografia I, n. 61.
- L. E. Garner, *On heights in the Collatz 3n+1 problem*, Discrete Math. 55 (1985) 57–64; Lagarias, bibliografia I, n. 72.
- S. Dutta, *Chronological verification of the Collatz conjecture using theoretically proven sieves*, EJMAA (2025): crivelli \(2^m\) precalcolati, senza ricongiungimenti misti a quanto risulta dall'abstract.
