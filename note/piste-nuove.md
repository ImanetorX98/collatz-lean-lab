# Piste nuove (non trovate in letteratura)

Stato al 10 dicembre 2026. Per ciò che è già noto vedi [letteratura-ricongiungimenti.md](letteratura-ricongiungimenti.md).

## 1. Ricongiungimenti nel limite inferiore sulla lunghezza dei cicli — GIÀ NOTA

**Aggiornamento del 10 dicembre 2026.** L'idea è già in Hercher 2018 (*Die Wurzel* 6–7/2018, p. 11–12). Nella versione calcolata al computer, per ogni elemento del ciclo e per i suoi successori si cercano predecessori \(m<n\), con il vincolo \(m>S\). Resta da capire solo se il suo programma usa la chiusura completa dei certificati, compresi i vincoli modulo 3 sui passi *precedenti* il minimo, o una ricerca limitata. Questo si può sapere solo dal codice o chiedendo all'autore. Il margine atteso è comunque piccolo.

### Testo originale della pista

**Contesto.** Hercher 2023 (Teorema 16, come Eliahou 1993) parte da
\[
\delta<\frac{K+L}{K}<\delta+\frac{\mu}{3\ln 2},\qquad \mu=\frac1K\sum_{x\ \text{dispari nel ciclo}}\frac1x ,\qquad \delta=\log_2 3 .
\]
Più piccolo è \(\mu\cdot X_0\le c\), più grande deve essere \(K\). Hercher ottiene \(c=3/4\) in teoria (Teorema 27) e, al computer, quanto basta per \(K>1{,}375\cdot10^{11}\) con \(X_0=3\cdot2^{69}\), cioè \(c\approx0{,}41\) (Corollario 29). Come unico ricongiungimento usa il Lemma 9: \((n_i-1)/2\) si ricongiunge al ciclo, quindi \(n_i>2X_0\).

**Osservazione chiave.** Ogni numero dell'albero dei predecessori di un elemento del ciclo, fuori dal ciclo, deve superare \(X_0\): se fosse \(\le X_0\) arriverebbe a 1, ma la sua orbita entra nel ciclo. Ne seguono vincoli più forti di quelli usati da Hercher:
- se il minimo \(n_i\) ha \(k_i=1\) e \(\ell_i\ge2\), il testimone \((n_i-1)/2\) è pari e il passo successivo dà \((n_i-1)/4\), dispari con \(T((n_i-1)/4)=T^3(n_i)\). Quindi \(n_i>4X_0\), non \(2X_0\) (verificato numericamente su \(1{,}25\cdot10^5\) casi);
- se \(\ell_{i-1}\) è pari, il minimo \(n_i\) è \(\equiv2\pmod3\) (Lemma 2.8 di Angeltveit), il suo predecessore dispari \((2n_i-1)/3\) è fuori dal ciclo, quindi \(n_i>\tfrac32X_0\). Hercher non usa questo vincolo, perché riguarda i passi *precedenti* il minimo;
- in generale ogni certificato misto della nostra ricerca esaustiva dà \(n_i\ge (N/c)\,X_0\) per la classe di \(n_i\).

**Obiettivo.** Calcolare la migliore costante \(c\) con tutti questi vincoli, come problema di *costo medio massimo* su un grafo finito di configurazioni locali (sequenze di \((k_i,\ell_i)\) con le classi di resto), con il vincolo di crescita nulla del ciclo. Confrontarla con quella di Hercher.

**Cosa può dare, realisticamente.** La prossima soglia, \(K\ge 8{,}9\cdot10^{11}\), con \(X_0=2^{71}\) richiede \(c<0{,}046\): fuori portata. Una costante migliore abbassa però il \(X_0\) necessario per quella soglia, oggi circa \(2^{74,1}\) con \(c=0{,}41\). Ogni 25% su \(c\) vale circa 0,4 bit di verifica, cioè settimane o mesi di calcolo.

## 2. Velocità di decadimento delle classi aperte

Misurare, e se possibile dimostrare, il tasso esponenziale con cui decade la quota di classi aperte per il minimo controesempio con tutti i ricongiungimenti, e confrontarlo con la sola discesa (\(\approx0{,}966\) per passo secondo la stima di Cramér per la passeggiata con incrementi \(\log_2(3/2)\) e \(-1\)). Serve il cercatore in C. Prima va controllata la letteratura sull'asintotica di \(S_k/2^k\).

## 3. Integrazione nel verificatore di Angeltveit

Aggiungere i certificati della ricerca esaustiva (2,4% di classi in meno a \(K=20\)) e la combinazione 2-adica × 3-adica. Guadagno piccolo, ma misurabile sul suo codice pubblico.
