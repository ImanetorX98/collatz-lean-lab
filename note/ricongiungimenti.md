# Esclusioni per ricongiungimento di orbite

Sia \(T(n)=n/2\) per \(n\) pari e \(T(n)=(3n+1)/2\) per \(n\) dispari. Per controesempio si intende un intero positivo la cui orbita non raggiunge 1.

## Criterio del minimo controesempio

Se \(1\le m<n\) e \(T^i(n)=T^j(m)\) per qualche \(i,j\ge0\), allora \(n\) non è il minimo controesempio. Infatti, se lo fosse, \(m\) raggiungerebbe 1 e ogni suo iterato raggiungerebbe 1 a sua volta, dato che \(T(1)=2\) e \(T(2)=1\). Lo stesso varrebbe quindi per \(n\). La discesa in avanti è il caso \(j=0\). Il ricongiungimento con un numero minore è già usato nelle verifiche computazionali di [Bařina](https://link.springer.com/article/10.1007/s11227-025-07337-0).

## Certificato per un'intera classe

Siano \(M=2^k\), \(0\le r<M\), e \(s_k(r)\) il numero di passi dispari nei primi \(k\) passi da \(r\). Vale
\[
T^k(Mq+r)=3^{s_k(r)}q+T^k(r).
\]
Per induzione, dopo \(j\le k\) passi la differenza tra le orbite di \(Mq+r\) e \(r\) vale \(2^{k-j}3^{s_j(r)}q\). Per \(j<k\) è pari, quindi le due orbite seguono lo stesso ramo. Il passo successivo dimezza la differenza nel ramo pari e la moltiplica per \(3/2\) nel ramo dispari.

Se \(0\le r'<r<M\) ha la stessa coppia \((s_k,T^k)\) di \(r\), allora, a parità di \(q\), l'orbita di \(Mq+r\) incontra quella dell'intero più piccolo \(Mq+r'\) al passo \(k\). Per \(Mq+r>1\) il testimone è positivo, perché \(T^k(0)=0\) e l'orbita di un intero positivo resta positiva.

**Esempio.** Le classi \(15\) e \(14\) modulo \(64\) hanno entrambe quattro passi dispari e immagine \(20\) al sesto passo. Per ogni \(q\ge0\),
\[
T^6(64q+15)=T^6(64q+14)=81q+20.
\]
Le prime sei immagini di \(64q+15\) sono \(96q+23,\ 144q+35,\ 216q+53,\ 324q+80,\ 162q+40,\ 81q+20\). Sono tutte maggiori di \(64q+15\). Il ricongiungimento esclude dunque un'intera classe che il test di discesa a sei passi lascia aperta.

## Predecessore più piccolo

Un minimo controesempio deve essere dispari, dato che ogni pari \(n>1\) scende a \(n/2\). Se \(n>1\) è dispari e \(n\equiv2\pmod3\), allora \(m=(2n-1)/3\) è un dispari positivo minore di \(n\) con \(T(m)=n\). Restano quindi soltanto \(n\equiv1,3\pmod6\). Per \(k\ge1\), ciascuna classe dispari modulo \(2^k\) ha tre estensioni modulo \(3\cdot2^k\). Il predecessore ne esclude esattamente una. Questo test è il primo livello del crivello modulo \(3^k\) di [Bařina](https://link.springer.com/article/10.1007/s11227-025-07337-0) (§3.2, Tabella 1), che a \(3^2\) esclude anche \(n\equiv4\pmod9\): per \(n=9t+4\) vale \(T^3(8t+3)=n\), con passi \(8t+3\to12t+5\to18t+8\to9t+4\).

## Limite dimostrato del crivello

A ogni profondità finita \(k\ge1\) sopravvive la classe \(r=2^k-1\). Per \(n=2^kq+r>1\), le prime \(k\) parità sono dispari e
\[
T^j(n)=3^j2^{k-j}(q+1)-1\qquad (0\le j\le k).
\]
Ogni passo fino a \(k\) cresce. Inoltre \(T(x)+1\le\frac32(x+1)\) per ogni \(x>0\). Se \(m<n\) e \(j\le k\), allora
\[
T^j(m)+1\le (3/2)^j(m+1)< (3/2)^k(n+1)=T^k(n)+1.
\]
Dunque nemmeno un ricongiungimento dall'intero minore al più in \(k\) passi può raggiungere il punto \(T^k(n)\). La stessa disuguaglianza si applica a ciascun punto precedente \(T^i(n)\) quando il cammino da \(m\) usa al più \(i\) passi. Tra gli \(n\) di questa classe si possono scegliere infiniti multipli di 3, che superano anche il test del predecessore.

Questo ostacolo lascia aperti i ricongiungimenti asimmetrici \(T^i(n)=T^j(m)\) con \(j>i\). L'esempio \(i=0,j=1\) è proprio il test del predecessore. I [conteggi](esperimenti-ricongiungimenti.md) misurano il guadagno dei criteri qui dimostrati.


## Ricongiungimenti misti

Il caso generale \(T^i(n)=T^j(m)\) con \(i\ne j\) si tratta con forme affini nel quoziente. Sia \(N=2^K3^B\), \(0\le r<N\), \(n=Nq+r\), e sia \(q_0=1\) se \(r<2\), altrimenti \(q_0=0\), così da escludere \(n\le1\).

**Lemma (passi su forme affini).** Sia \(y(q)=aq+b\) con \(a,b\ge0\) interi.

1. *Avanti.* Se \(a\) è pari, la parità di \(y(q)\) è quella di \(b\) per ogni \(q\), e \(T(y(q))=a'q+b'\) con \((a',b')=(a/2,\,b/2)\) se \(b\) è pari, \((3a/2,\,(3b+1)/2)\) se \(b\) è dispari.
2. *Indietro, ramo pari.* \(T(2aq+2b)=aq+b\) per ogni \(q\).
3. *Indietro, ramo dispari.* Se \(3\mid a\), \(b\equiv2\pmod3\) e \(d=(2b-1)/3\) è dispari, allora \(m(q)=\tfrac{2a}{3}q+d\) è dispari per ogni \(q\) (il coefficiente è pari) e \(T(m(q))=\tfrac{3m(q)+1}{2}=aq+b\).

*Dimostrazione.* Calcolo diretto in ciascun caso. \(\square\)

Partendo da \((a,b)=(N,r)\) si possono fare al più \(K\) passi in avanti, perché ognuno toglie un fattore 2 da \(a\). Ogni passo dispari in avanti aggiunge un fattore 3, che un passo dispari all'indietro può poi consumare.

**Teorema (certificato misto).** Supponiamo che \(i\) passi in avanti da \((N,r)\) portino a \((a,b)\), e che \(j\) passi all'indietro da \((a,b)\) portino a \((c,d)\), con
\[
c\le N\qquad\text{e}\qquad cq_0+d<Nq_0+r .
\]
Allora per ogni \(q\ge q_0\) l'intero \(m=cq+d\) soddisfa \(1\le m<n\) e \(T^i(n)=T^j(m)\). Di conseguenza nessun elemento della classe \(r \bmod N\) è il minimo controesempio.

*Dimostrazione.* L'uguaglianza segue dal lemma, applicato passo per passo. Per la disuguaglianza: \(m<n\) equivale a \(d-r<(N-c)q\), che vale in \(q_0\) per ipotesi e il cui lato destro non decresce in \(q\) perché \(c\le N\). Infine \(m\ne0\): altrimenti \(T^i(n)=T^j(0)=0\), mentre l'orbita di un intero positivo resta positiva. Si conclude con il criterio del minimo controesempio. \(\square\)

Casi particolari: \(j=0\) è la discesa, \(i=0\) è il crivello dei predecessori (modulo \(3^B\)), \(i=j\) con \(B=0\) è il ricongiungimento allo stesso passo della sezione precedente.

**Esempio (\(j<i\)).** Per \(n=256q+207\) vale \(T^6(n)=T(216q+175)\). I sei passi da \(n\) hanno parità \(1,1,1,1,0,0\) e portano a \(324q+263\); infatti \(216q+175\) è dispari e \(T(216q+175)=324q+263\). Il minore \(m=216q+175\) arriva allo stesso punto con cinque passi in meno.

**Struttura.** Nei certificati con \(j<i\) trovati, \(c=2^{K-\delta}3^{x}\) con \(\delta=i-j\) e \(3^x<2^\delta\). Quindi \(m\approx(3^x/2^\delta)\,n\). A \(K=16\) compaiono \(\delta\in\{2,5,8,10,13\}\), cioè coppie con \(3^x\) appena sotto \(2^\delta\): \(3<4\), \(27<32\), \(243<256\), \(729<1024\), \(6561<8192\).

La disuguaglianza della sezione «Limite dimostrato del crivello» esclude ogni certificato con \(j\le i\le K\) per la famiglia \(n\equiv-1\pmod{2^K}\). Per quella famiglia restano quindi solo i certificati con \(j>i\), che richiedono fattori 3 nel modulo. I [conteggi](esperimenti-ricongiungimenti.md) mostrano quanto rende ciascun tipo.
