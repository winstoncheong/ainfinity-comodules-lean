# A-infinity (co)algebras and (co)modules in monoidal DG categories — definition layer

Statement-fidelity source for the Lean formalization, extracted from
Anno–Arkhipov–Logvinenko (AAL).
This file contains **definitions and precise statements only** (no proofs);
every item cites the paper section/equation it comes from so that Lean
definitions can be checked against it line by line.

## Source papers

- **Primary: arXiv:2303.11826** — R. Anno, S. Arkhipov, T. Logvinenko,
  *$`A_{\infty}`$-structures in monoidal DG categories and strong homotopy
  unitality*. The arXiv e-print is the **short version** of the paper
  (source file `a-infinity-modules-over-monads-and-strong-homotopy-unitality-short.tex`,
  7538 lines); several proofs are abbreviated or deferred to the companion papers below.
- **Companion 1: arXiv:2303.11796** — Anno–Logvinenko, *Unbounded twisted complexes*.
  Supplies the language (and the bicomplex / row-vs-column totalization machinery,
  Def. 4.2, Cor. 5.13, Cor. 5.14, Thm. A.2) in which all AAL definitions are phrased.
- **Companion 2: arXiv:1612.09530** — Anno–Logvinenko, *Bar category of modules and
  homotopy adjunction for tensor functors*. Supplies the bar-category technology
  reused in AAL §3.9–§3.10 (bar-construction as a complex of $`A_{\infty}`$-modules,
  free/forgetful functors; see §2.10 and §4.5 of the companion for the monoidal
  structure on $`{\mathbf{Mod}\text{-}{\mathcal{A}}}`$ and §5 for the transfer-of-structure theorem cited as Thm. A.2).
- Classical reference used throughout for comparison: Lefèvre-Hasegawa,
  *Sur les $`A_{\infty}`$-catégories* (Thèse, Def. 1.2.1.1, Def. 1.2.1.2,
  Lemme 1.2.2.1, §4.1).

AAL §1 (Introduction, esp. §1.1–§1.9) is a readable summary of everything below;
proof details live in §§2–7.

---

## 1. The setting (AAL §2.1, §2.3)

Fix a ground field or commutative ring $`k`$ and a universe $`\mathbb{U}`$.
$`{\mathbf{Mod}\text{-}k}`$ is the DG category of $`\mathbb{U}`$-small complexes of $`k`$-modules,
cocomplete closed symmetric monoidal under $`\otimes_k`$.

- A **DG category** is a category enriched over $`{\mathbf{Mod}\text{-}k}`$ (AAL §2.1, following
  Anno–Logvinenko *Spherical DG-functors* §2–4).
- Work in an arbitrary **monoidal DG category** $`{\mathcal{A}}`$ (Mac Lane VII.1):
  monoidal product $`\otimes`$, unit $`1_{{\mathcal{A}}}`$ (written $`\mathrm{Id}`$ for the unit object
  when viewed as an endomorphism in examples), associator $`\alpha`$, unitors
  $`\rho,\lambda`$. Everything works equally for a DG bicategory; the monoidal
  language is expositional (AAL §2.3).
- **Ambient category** $`{\mathcal{B}}`$: unbounded twisted complexes over $`{\mathcal{A}}`$ are defined
  relative to a fully faithful embedding $`{\mathcal{A}} \hookrightarrow {\mathcal{B}}`$ into a DG
  category with countable direct sums and shifts. In §§3–4, $`{\mathcal{B}} = {\mathbf{Mod}\text{-}{\mathcal{A}}}`$
  (right $`{\mathcal{A}}`$-modules = functors $`{\mathcal{A}}^{\mathrm{op}} \to {\mathbf{Mod}\text{-}k}`$) via Yoneda;
  from §5 on, $`{\mathcal{B}}`$ is an abstract ambient category satisfying cocompleteness /
  strong pretriangulatedness assumptions (AAL §2.3, intro to §5). When
  $`{\mathcal{A}} = {\mathbf{Mod}\text{-}{\mathcal{C}}}`$ for small $`{\mathcal{C}}`$, take $`{\mathcal{B}} = {\mathcal{A}}`$ itself.
- The Yoneda embedding $`{\mathcal{A}} \hookrightarrow {\mathbf{Mod}\text{-}{\mathcal{A}}}`$ is **strong monoidal** for the
  induced monoidal structure on $`{\mathbf{Mod}\text{-}{\mathcal{A}}}`$
  (Gyenge–Koppensteiner–Logvinenko, *Heisenberg category*, §4.5; AAL §3.5).
  Hence an $`A_{\infty}`$-algebra in $`{\mathcal{A}}`$ may also be viewed in $`{\mathbf{Mod}\text{-}{\mathcal{A}}}`$
  (written $`{A^{{\mathbf{Mod}\text{-}{\mathcal{A}}}}}`$ when the distinction matters).

## 2. Unbounded twisted complexes (AAL §2.2 = companion 2303.11796, summary)

**Definition (AAL Def. 2.2.1).**
An *unbounded twisted complex* over $`{\mathcal{A}}`$ relative to $`{\mathcal{B}}`$ consists of objects
$`a_i \in {\mathcal{A}}`$ ($`i \in \mathbb{Z}`$) and degree $`i-j+1`$ morphisms
$`\alpha_{ij} \colon a_i \to a_j`$ such that $`\sum \alpha_{ij}`$ is an endomorphism
of $`\bigoplus_i a_i[-i]`$ in $`{\mathcal{B}}`$ and the **twisted complex condition** holds:

```math
\qquad\text{(TC)}\quad (-1)^j\, d\alpha_{ij} + \sum_k \alpha_{kj} \circ \alpha_{ik} = 0.
```

Morphisms: $`\hom^\bullet((a_i,\alpha),(b_i,\beta)) = \hom^\bullet_{{\mathcal{B}}}(\bigoplus_k a_k[-k], \bigoplus_l b_l[-l])`$ with
$`f \in \hom^q(a_k,b_l)`$ of degree $`q+l-k`$ and differential
$`df = (-1)^l d_{{\mathcal{A}}}f + \sum_m (\beta_{lm}\circ f - (-1)^{q+l-k} f\circ\alpha_{mk})`$.
This gives the DG category $`\mathrm{{Tw}}^{\pm}_{{\mathcal{B}}}({\mathcal{A}})`$ (usually $`\mathrm{{Tw}}^{\pm}({\mathcal{A}})`$).

- Convolution $`\mathrm{{Conv}} \colon \mathrm{{Tw}}^{\pm}_{{\mathcal{B}}}({\mathcal{A}}) \hookrightarrow {\mathbf{Mod}\text{-}{\mathcal{B}}}`$ is fully
  faithful; $`{\mathcal{A}} \hookrightarrow \mathrm{{Tw}}^{\pm}_{{\mathcal{B}}}({\mathcal{A}})`$ embeds objects in degree 0.
- $`{\mathcal{B}}`$ *admits convolutions* if $`{\mathcal{B}} \hookrightarrow \mathrm{{Tw}}^{\pm}_{{\mathcal{B}}}({\mathcal{B}})`$ is an
  equivalence (then convolution lands back in $`{\mathcal{B}}`$).
- $`\mathrm{{Tw}}^{+}`$/$`\mathrm{{Tw}}^{-}`$: bounded above / bounded below; *one-sided* if
  $`\alpha_{ij} = 0`$ for $`j \le i`$; $`\mathrm{Pre\text{-}Tr}^\bullet({\mathcal{A}})`$: one-sided complexes.
- Conventions (AAL §3.6): $`\mathrm{{Tw}}^{\pm}({\mathcal{A}})`$, $`\mathrm{{Tw}}^{\pm}({\mathbf{Mod}\text{-}{\mathcal{A}}})`$ are relative to
  $`{\mathbf{Mod}\text{-}{\mathcal{A}}}`$; $`\mathrm{{Tw}}^{\pm}({{\mathbf{Nod}_{\infty}}\text{-}A})`$, $`\mathrm{{Tw}}^{\pm}({{\mathbf{Nod}_{\infty}}\text{-}{A^{{\mathbf{Mod}\text{-}{\mathcal{A}}}}}})`$ relative to $`{{\mathbf{Nod}_{\infty}}\text{-}{A^{{\mathbf{Mod}\text{-}{\mathcal{A}}}}}}`$
  (which admits unbounded convolutions, companion Cor. 5.14).

## 3. Sign conventions (read before formalizing!)

All signs below are exactly as in AAL / Lefèvre-Hasegawa:

1. **$`A_{\infty}`$ operations have degree $`2-i`$.** Morphisms $`f_i`$ of degree
   $`j`$ have components of degree $`j-i+1`$; bimodule operations $`p_{ij}`$ have
   degree $`1-i-j`$.
2. **Stasheff signs are Lefèvre's**, $`(-1)^{jk+l}`$ in
   $`\sum_{j+k+l=i}(-1)^{jk+l}\, m_{j+1+l}\circ(\mathrm{Id}^j\otimes m_k\otimes\mathrm{Id}^l)=0`$
   (AAL (1.1) = (3.5), Lefèvre Déf. 1.2.1.1).
   ⚠️ **Fidelity warning:** this differs from the Getzler–Jones/Keller sign
   $`(-1)^{r+st}`$ currently used in Tau Ceti's
   `TauCeti/Algebra/Homology/AInfinity/Stasheff.lean` (`SIₙ`).
   The two conventions agree on which *unsuspended* structures they describe
   only up to the documented suspension-sign translation; any Lean bridge
   between Tau Ceti's `mₙ` and AAL's $`m_i`$ must carry an explicit sign
   reconciliation lemma. Do **not** silently mix the two.
3. **Bar differentials carry $`(-1)^{(i-1)(k+1)}(-1)^{jk}`$** (AAL (3.1), (3.8),
   (3.9); cobar versions (6.1), (6.3), (6.4) below). The overall minus sign
   relating $`\mu[1]`$ to the tensor-coalgebra coderivation is tracked in
   AAL Lemma 3.1.3 (see §4).
4. **Bimodule/bicomodule signs**: morphism components carry
   $`(-1)^{i(l+m)+k(i+j)}`$ (AAL §3.4, §6.3); left-module morphism components
   carry $`(-1)^{(j+k)(i-1)}`$ vs. $`(-1)^{j(i-1)}`$ on the right (AAL §3.3, §6.2).
5. **Twisted-complex condition** is $`(-1)^j d\alpha_{ij} + \sum_k\cdots = 0`$,
   with the $`(-1)^j`$ twist (AAL (2.1)).

---

## 4. $`A_{\infty}`$-algebras (AAL §3.1)

Let $`{\mathcal{A}}`$ be monoidal DG, $`A \in {\mathcal{A}}`$, $`m_i \colon A^i \to A`$ degree $`2-i`$
($`i \ge 2`$).

**Non-augmented bar-construction** (AAL Def. 3.1.1, (3.1)–(3.2)):
objects $`A^{i+1}`$ in degree $`-i`$ ($`i \ge 0`$), degree $`1-k`$ maps
$`d_{(i+k)i} \colon A^{i+k} \to A^i`$,

```math
\qquad\text{(3.1)}\quad d_{(i+k)i} := (-1)^{(i-1)(k+1)}\sum_{j=0}^{i-1}(-1)^{jk}\,
      \mathrm{Id}^{\,i-j-1}\otimes m_{k+1}\otimes\mathrm{Id}^{\,j}.
```

Pictorially (AAL (3.2)): $`\cdots \to A^4 \to A^3 \to A^2 \xrightarrow{m_2} A`$
with higher arrows $`m_3, m_4 - Am_3 - m_3A`$, etc. (see paper diagram).

**Definition (AAL Def. 3.1.2).** $`(A, m_i)`$ is an $`A_{\infty}`$-*algebra in* $`{\mathcal{A}}`$
if $`{B^{{\text{na}}}_\infty}(A)`$ is a twisted complex over $`{\mathcal{A}}`$.

Comparison with the classical definition (Lefèvre Déf. 1.2.1.1):

- **Lemma (AAL Lemma 3.1.3).** With $`w \colon A[1] \xrightarrow{\sim} A`$ the
  degree-1 identity map, $`\sum w^i`$ identifies the coderivation of
  $`\bigoplus (A[1])^i`$ induced by $`\sum_{i\ge2} m_i`$ with $`\mu[1]`$
  (up to the computed overall sign), where $`\mu`$ is the sum of the bar
  differentials. Hence $`A_{\infty}`$-structures on $`A`$ are in bijection with
  differentials on $`\bigoplus_{i\ge1}(A[1])^i`$ extending the internal one
  (Lefèvre Lemme 1.2.2.1 generalized).
- **Corollary (AAL Cor. 3.1.4).** For $`{\mathcal{A}} = {\mathbf{Mod}\text{-}k}`$ or $`k_S`$-$`\mathrm{mod}`$-$`k_S`$,
  AAL Def. 3.1.2 $`\iff`$ Lefèvre's definition $`\iff`$ coderivation-squared-zero.
- **Proposition (AAL Prop. 3.1.5).** The twisted-complex conditions for the
  arrows $`m_i \colon A^i \to A`$ are exactly

```math
\qquad\text{(3.4)}\quad d_{{\mathcal{A}}}m_i + \sum_{\substack{j+k+l=i\\ k\ge 2}}
      (-1)^{jk+l}\, m_{j+1+l}\circ(\mathrm{Id}^j\otimes m_k\otimes\mathrm{Id}^l) = 0
      \qquad (i \ge 2),
```

  and (3.4) implies *all* twisted-complex conditions (by the universal property
  of tensor coalgebras: $`d(b)+b\circ b`$ is determined by its
  $`(A[1])^k \to A[1]`$ components). So in practice: **$`(A,m_i)`$ is an
  $`A_{\infty}`$-algebra iff (3.4) holds.** The terms involving the internal
  differential $`m_1`$ of the classical (1.1) are absorbed into $`d_{{\mathcal{A}}}m_i`$,
  because individual maps $`\mathrm{Id}\otimes m_1\otimes\mathrm{Id}`$ do not exist in
  $`{\mathbf{Mod}\text{-}{\mathcal{A}}}`$ (they are not $`{\mathcal{A}}`$-linear); only their sum — the natural
  differential — does (AAL discussion after Cor. 3.1.4).

**Morphisms** (AAL Defs. 3.1.6–3.1.7, Prop. 3.1.8): for
$`f_i \colon A^i \to B`$ of degree $`1-i`$, the bar-construction
$`B_\infty(f_\bullet) \colon {B^{{\text{na}}}_\infty}(A) \to {B^{{\text{na}}}_\infty}(B)`$ has
$`A^{i+k}\to B^i`$ component
$`\sum_{t_1+\dots+t_i=i+k}(\pm)\, f_{t_1}\otimes\dots\otimes f_{t_i}`$
(sign: $`(-1)^{\sum_{l\ge2}(1-t_l)\sum_{n\le l}t_n}`$); $`f_\bullet`$ is a morphism
iff this is a closed degree-0 twisted-complex map, equivalently iff

```math
\qquad\text{(3.6)}\quad d_{{\mathcal{A}}}f_i + \sum_{i_1+\dots+i_r=i}(\pm)\,m_r\circ(f_{i_1}\otimes\dots\otimes f_{i_r})
      - \sum_{\substack{j+k+l=i\\k\ge2}}(-1)^{jk+l}\,
        f_{j+1+l}\circ(\mathrm{Id}^j\otimes m_k\otimes\mathrm{Id}^l) = 0,
```

  with $`r`$-sum sign $`(-1)^{\sum_{2\le u<r}((1-i_u)\sum_{1\le v\le u}i_v)}`$.
  The $`A^i \to B`$ components determine all the rest.

## 5. $`A_{\infty}`$-modules (AAL §3.2–§3.3)

Right module: $`E \in {\mathcal{A}}`$, $`p_i \colon E\otimes A^{i-1} \to E`$ degree $`2-i`$.
**Right bar-construction** $`B_\infty(E)`$ (AAL Def. 3.2.1, (3.8)): objects
$`E\otimes A^i`$ in degree $`-i`$,

```math
\qquad\text{(3.8)}\quad d_{(i+k)i} := (-1)^{(i-1)(k+1)}
   \Bigl(\sum_{j=0}^{i-2}(-1)^{jk}\mathrm{Id}^{i-j-1}\otimes m_{k+1}\otimes\mathrm{Id}^j
   + (-1)^{(i-1)k} p_{k+1}\otimes\mathrm{Id}^{i-1}\Bigr).
```

Left module: $`p_i \colon A^{i-1}\otimes E \to E`$ (AAL Def. 3.2.2, (3.9)):

```math
\qquad\text{(3.9)}\quad d_{(i+k)i} := (-1)^{(i-1)(k+1)}
   \Bigl(\sum_{j=1}^{i-1}(-1)^{jk}\mathrm{Id}^{i-j-1}\otimes m_{k+1}\otimes\mathrm{Id}^j
   + \mathrm{Id}^{i-1}\otimes p_{k+1}\Bigr).
```

Mnemonic: replace each $`m`$ by $`p`$ whenever its domain involves $`E`$.
$`(E,p_i)`$ is a **right/left $`A_{\infty}`$-$`A`$-module** if $`B_\infty(E)`$ is a
twisted complex.

**Morphisms** (AAL Defs. 3.2.4–3.2.5): a degree-$`j`$ map
$`f_\bullet \colon (E,p)\to(F,q)`$ is $`f_i \colon E\otimes A^{i-1}\to F`$
(resp. $`A^{i-1}\otimes E \to F`$) of degree $`j-i+1`$; bar-construction components
$`E\otimes A^{i+k-1}\to F\otimes A^{i-1}`$:
$`(-1)^{j(i-1)} f_{k+1}\otimes\mathrm{Id}^{i-1}`$ (right);
$`A^{i+k-1}\otimes E \to A^{i-1}\otimes F`$:
$`(-1)^{(j+k)(i-1)}\mathrm{Id}^{i-1}\otimes f_{k+1}`$ (left).

**DG categories $`{{\mathbf{Nod}_{\infty}}\text{-}A}`$, $`{A\text{-}{\mathbf{Nod}_{\infty}}}`$** (AAL §3.2): objects = modules; hom complexes
= $`A_{\infty}`$-morphisms with differential/composition induced from the bar
constructions; identity = $`(f_1=\mathrm{Id}, f_{\ge2}=0)`$.

## 6. $`A_{\infty}`$-bimodules (AAL §3.3)

$`M \in {\mathcal{A}}`$, $`p_{ij} \colon A^i\otimes M\otimes B^j \to M`$ degree $`1-i-j`$
($`i+j\ge1`$). The **bimodule bar-construction** is a *twisted bicomplex*
(companion §4): objects $`A^i\otimes M\otimes B^j`$ in bidegree $`(-i,-j)`$,
with total maps defined by (AAL (3.10))

```math
\qquad\text{(3.10)}\quad (-1)^{(i+j)(k+1)}\sum_{r=0}^{i+j}(-1)^{rk}\,
      \mathrm{Id}^{i+j-r}\otimes (pmn)_{k+1}\otimes\mathrm{Id}^r,
```

where $`(pmn)_{k+1}`$ is whichever of $`p_{s,t}`$ ($`s+t=k`$), $`m_{k+1}`$, $`n_{k+1}`$
applies to that length-$`(k+1)`$ factor. $`(M,p_{ij})`$ is an **$`A`$-$`B`$-bimodule**
if this is a twisted complex. Morphisms $`f_{lm} \colon A^l\otimes M\otimes B^m \to N`$` of degree `$k-l-m$ induce components
$`(-1)^{i(l+m)+k(i+j)}\mathrm{Id}^i\otimes f_{l,m}\otimes\mathrm{Id}^j`$; DG category $`{A\text{-}{\mathbf{Nod}_{\infty}}\text{-}B}`$.

**Theorem (AAL Thm. 3.3.4).** With $`{\left({{\mathbf{Nod}_{\infty}}\text{-}A}\right)^{\text{bicat}}}`$/$`{\left({A\text{-}{\mathbf{Nod}_{\infty}}}\right)^{\text{bicat}}}`$ the DG bicategories
built from $`{{\mathbf{Nod}_{\infty}}\text{-}A}`$/$`{A\text{-}{\mathbf{Nod}_{\infty}}}`$ with 1-composition from $`\otimes`$,
$`({A\text{-}{\mathbf{Nod}_{\infty}}})\text{-}B \simeq {A\text{-}{\mathbf{Nod}_{\infty}}\text{-}B} \simeq A\text{-}({{\mathbf{Nod}_{\infty}}\text{-}B})`$ via
$`\mathcal{C}xcol\circ B_\infty^A\circ B_\infty^B`$, $`B_\infty^{A\text{-}B}`$,
$`\mathcal{C}xrow\circ B_\infty^B\circ B_\infty^A`$ (row/column totalizations, companion
Def. 4.2; one side needs the sign-twist automorphism
$`(a_{ij},\alpha_{ijkl}) \mapsto (a_{ij},(-1)^{ij+kl}\alpha_{ijkl})`$).

## 7. Free modules, Yoneda, Homotopy Lemma, bar-resolution (AAL §§3.4–3.9)

- **Free module** (AAL Def. 3.4.1): $`(E\otimes A,\; p_i = \mathrm{Id}_E\otimes m_i)`$.
  $`A^i`$ is the free module on $`A^{i-1}`$. **Free functor**
  $`\mathbf{Free} \colon {\mathcal{A}} \to {\mathbf{Free}\text{-}A}`$, $`\alpha \mapsto (\alpha\otimes\mathrm{Id}, 0, \dots)`$;
  **forgetful** $`\mathbf{Forg} \colon {{\mathbf{Nod}_{\infty}}\text{-}A} \to {\mathcal{A}}`$, $`f_\bullet \mapsto f_1`$.
- **Yoneda** $`\Upsilon \colon {{\mathbf{Nod}_{\infty}}\text{-}A} \to {{\mathbf{Nod}_{\infty}}\text{-}{A^{{\mathbf{Mod}\text{-}{\mathcal{A}}}}}}`$ induced by $`{\mathcal{A}}\hookrightarrow{\mathbf{Mod}\text{-}{\mathcal{A}}}`$
  (AAL Def. 3.5.1); it fits in a **homotopy fiber square** with the forgetful
  functors (AAL Prop. 3.5.2, via Tabuada's model structure: $`\mathbf{Forg}`$ is a
  fibration — split epi on homs + transfer of structure, companion Thm. A.2).
  Corollary: $`(E,p)\in{{\mathbf{Nod}_{\infty}}\text{-}{A^{{\mathbf{Mod}\text{-}{\mathcal{A}}}}}}`$ is homotopy equivalent to something in $`{{\mathbf{Nod}_{\infty}}\text{-}A}`$
  iff $`E`$ is homotopy equivalent to something in $`{\mathcal{A}}`$.
- **Acyclic** = underlying object null-homotopic in $`{\mathcal{A}}`$ (AAL Def. 3.7.1).
- **Homotopy Lemma (AAL Lemma 3.7.2).** (i) $`(E,p)`$ null-homotopic in $`{{\mathbf{Nod}_{\infty}}\text{-}A}`$
  iff acyclic (contracting homotopy built inductively:
  $`d(h_1,\dots,h_n)=( \mathrm{Id},0,\dots,0)`$, step uses $`h_{n+1} = -h\circ x_{n+1}`$);
  (ii) same for twisted complexes in $`\mathrm{{Tw}}^{\pm}({{\mathbf{Nod}_{\infty}}\text{-}A})`$ (via
  $`\Phi \colon \mathrm{{Tw}}^{\pm}({{\mathbf{Nod}_{\infty}}\text{-}A}) \hookrightarrow {{\mathbf{Nod}_{\infty}}\text{-}{A^{\mathrm{{Tw}}^{\pm}{\mathcal{A}}}}}`$, companion Prop. 5.12);
  (iii) $`f_\bullet`$ is a homotopy equivalence in $`{{\mathbf{Nod}_{\infty}}\text{-}A}`$ iff $`f_1`$ is one in
  $`{\mathcal{A}}`$ (cone is a two-term twisted complex).
- **Lifts $`\pi_i`$, $`\mu_i`$** (AAL Def. 3.8.1): $`E\otimes A^{i-1} \to (E,p)`$ with
  $`(\pi_i)_j = (-1)^{(i-1)(j-1)}p_{i+j-1}`$; for free modules
  $`\mathrm{Id}\otimes\mu_i`$ with $`(\mu_i)_j = (-1)^{(i-1)(j-1)}\mathrm{Id}\otimes m_{i+j-1}`$.
- **Bar-construction as a complex of modules** (AAL Prop. 3.8.2, Def. 3.8.3):
  $`B_\infty(E,p) \in {\mathrm{Pre\text{-}Tr}^{-}}({{\mathbf{Nod}_{\infty}}\text{-}A})`$ — replace objects by free modules,
  operations not touching the rightmost $`A`$ by their free-functor images,
  those touching it by $`\mu_k`$/$`\pi_k`$. Functor
  $`B_\infty \colon {{\mathbf{Nod}_{\infty}}\text{-}A} \to {\mathrm{Pre\text{-}Tr}^{-}}({{\mathbf{Nod}_{\infty}}\text{-}A})`$ over $`\mathbf{Forg}`$ (AAL (3.15)).
- **Bar-resolution** (AAL Def. 3.9.1): $`{\bar{B}_\infty}(E,p) =   B_\infty(E,p)_{\deg\le-1}[-1] \in {\mathrm{Pre\text{-}Tr}^{-}}({\mathbf{Free}\text{-}A})`$
  (drop the degree-0 term, shift; overall sign twist $`(-1)^{\deg f}`$ on maps).
  **$`\rho \colon {\bar{B}_\infty} \to \mathrm{Id}`$** (AAL Def. 3.9.3): the discarded
  components ($`\pi_2, \pi_3, \dots`$); homotopy-natural (naturality up to the
  homotopy $`f_{\bullet+\bullet}`$, AAL (3.19)).
- **Proposition (AAL Prop. 3.9.4).** $`\rho`$ is a homotopy equivalence on every
  module with acyclic bar-construction (total complex of $`\rho`$ is $`B_\infty`$;
  apply Homotopy Lemma).

## 8. Unitality I: algebras (AAL §4.1)

- **Strictly unital** (AAL Def. 4.1.1): $`\eta \colon \mathrm{Id}\to A`$ with
  $`m_2\circ(\eta\otimes\mathrm{Id}) = m_2\circ(\mathrm{Id}\otimes\eta) = \mathrm{Id}`$ and
  $`m_i\circ(\mathrm{Id}^j\otimes\eta\otimes\mathrm{Id}^k) = 0`$ ($`i\ge3`$).
- **Weakly homotopy unital**: same with $`\mathrm{Id} + dh^{r/l}`$ on the right.
- **$`H`$-unital**: $`{B^{{\text{na}}}_\infty}(A)`$ null-homotopic in $`{\mathrm{Pre\text{-}Tr}^{-}}({\mathcal{A}})`$.
  Strict $`\Rightarrow`$ $`H`$-unital (contracting homotopy $`\eta\otimes\mathrm{Id}^i`$);
  weak $`\not\Rightarrow`$ $`H`$ in general (Lefèvre's proof via minimal models
  fails outside $`k`$-$`\mathrm{mod}`$-$`k`$; Cor. 4.1.2.7 does not generalize).
- **Strongly homotopy unital** (AAL Def. 4.1.3): $`\eta`$ plus degree-$`(-1)`$
  endomorphisms $`h^r_\bullet`$ (in $`{{\mathbf{Nod}_{\infty}}\text{-}A}`$), $`h^l_\bullet`$ (in $`{A\text{-}{\mathbf{Nod}_{\infty}}}`$) with

```math
\qquad\text{(4.3)}\quad \mu_2\circ\eta A = \mathrm{Id}_A + dh^r_\bullet,\qquad
      \mu_2\circ A\eta = \mathrm{Id}_A + dh^l_\bullet,
```

  i.e. weak unitality lifted from $`{\mathcal{A}}`$ to module categories.
  **Lemma (AAL Lemma 4.1.4):** strong $`\Rightarrow`$ $`H`$-unital (same
  contracting homotopy, now a twisted-complex map by strong unitality).
- **Bimodule homotopy unital** (AAL Def. 4.1.5): a degree-0 map
  $`{\tilde{\eta}}_{\bullet\bullet} \colon \mathrm{Id}_{{\mathcal{A}}} \to A`$ in $`{A\text{-}{\mathbf{Nod}_{\infty}}\text{-}A}`$
  ($`A`$ acting on itself by $`p_{ij} = m_{i+j+1}`$; $`\mathrm{Id}_{{\mathcal{A}}}`$ with zero action)
  with $`(d{\tilde{\eta}})_{10} = (d{\tilde{\eta}})_{01} = \mathrm{Id}_A`$.
  **Theorem (AAL Thm. 4.1.6):** equivalent to $`(\eta, h^l_\bullet,   h^r_\bullet, \kappa_{\bullet\bullet})`$` with `$d\eta = 0$,
  $`dh^r = \mathrm{Id} - \mu_2\circ\eta A`$, $`dh^l = \mathrm{Id} - \mu_2\circ A\eta`$,
  $`d\kappa = \mu_2\circ(h^l A - Ah^r) - \mu_3\circ A\eta A`$
  (a small truncation of the Fukaya–Oh–Ohta–Ono structure).

## 9. Unitality II: modules; Free–Forgetful; Kleisli; derived category (AAL §§4.2–5)

- $`(E,p)`$ is **$`H`$-unital** if $`B_\infty(E,p)`$ is acyclic; **strictly unital**
  if $`p_{i+2}\circ(EA^j\eta A^{i-j}) = \delta_{i,0}\mathrm{Id}_E`$;
  **homotopy unital** if $`p_2\circ E\eta = \mathrm{Id}_E + dh`$ in $`{\mathcal{A}}`$ (AAL §4.2).
- **Strongly homotopy unital module** (AAL Def. 4.2.6): with
  $`\chi \colon (E,p) \to {\bar{B}_\infty}(E,p)`$ lifting $`E\eta`$ (built from
  $`{\tilde{\eta}}`$; needs $`A`$ bimodule homotopy unital) and $`\rho`$ as above,

```math
\rho\circ\chi = \mathrm{Id} + dh_\bullet \quad \text{in } {{\mathbf{Nod}_{\infty}}\text{-}A}.
```

  Stable under homotopy equivalences (Lemma 4.2.7); free modules are strongly
  homotopy unital (Lemma 4.2.8).
- **Theorem (AAL Thm. 4.2.9).** $`A`$ strongly homotopy unital $`\Rightarrow`$
  (homotopy unital $`\iff`$ $`H`$-unital); if $`A`$ is bimodule homotopy unital,
  both $`\iff`$ strongly homotopy unital. (Chi–Rho Lemma 4.2.12: strong
  unitality $`\iff`$ $`\rho`$ is a homotopy equivalence in $`{{\mathbf{Nod}_{\infty}}\text{-}A}`$.)
- **Free–Forgetful homotopy adjunction** (AAL Thm. 4.3.x): for $`H`$-unital $`A`$,
  $`\mathbf{Free} \dashv \mathbf{Forg}`$ up to homotopy on $`H`$-unital modules.
- **Kleisli category** (AAL Def. 4.4.1): classical $`A_{\infty}`$-category with
  objects = objects of $`{\mathcal{A}}`$, $`\hom_{{\mathcal{K}\mathcal{S}(A)}}(E,F) = \hom_{{\mathcal{A}}}(E,FA)`$, and

```math
\qquad\text{(4.4)}\quad m_n^{{\mathcal{K}\mathcal{S}(A)}}(\alpha_1,\dots,\alpha_n) =
      E_{n+1}m_n^A \circ (\alpha_n A^{n-1}) \circ \dots \circ (\alpha_2 A)
      \circ \alpha_1.
```

  Well-defined $`A_{\infty}`$-category (Lemma 4.4.2); $`f_\bullet \colon {\mathcal{K}\mathcal{S}(A)} \to {\mathbf{Free}\text{-}A}`$ is an $`A_{\infty}`$-quasi-equivalence for strongly
  homotopy unital $`A`$ (Thm. 4.4.4).
- **Derived category** (AAL Def. 5.1.1): $`D(A)`$ = triangulated cocomplete hull
  of $`H^0({{\mathbf{Nod}_{\infty}^{hu}}\text{-}A})`$ in $`H^0({\mathbf{Nod}_{\infty}}\text{-}A^{{\mathcal{B}}})`$; $`D_c(A)`$ = compacts.
  $`H`$-unital $`A`$: $`D(A)`$ = hull of free modules (Prop. 5.2.1).
  Strongly homotopy unital $`A`$: $`D_c(A) \simeq D_c(\mathbf{Free}_S\text{-}A) \simeq D_c(\mathcal{K}\mathcal{S}_S(A))`$ for compact generators $`S`$ (Thm. 5.3.x);
  $`A_{\infty}`$-quasi-isomorphism $`\Rightarrow`$ $`D`$-equivalence (Cor.).

## 10. $`A_{\infty}`$-coalgebras (AAL §6.1)

⚠️ **Ambient dependence.** Bar-constructions have finitely many arrows out of
each term, so §§3–5 are independent of $`{\mathcal{B}}`$. Cobar-constructions have
infinitely many arrows *into* each term; "twisted complex" now means in
$`\mathrm{{Twbi}}^\pm_{{\mathcal{B}}}({\mathcal{A}})`$ and **what counts as a coalgebra/comodule depends on
the fixed $`{\mathcal{B}}`$** (AAL §6 intro). The Homotopy Lemma proof breaks (the
inductively built contracting homotopy need not be a valid twisted-complex
map), forcing the strong-counitality package below.

Let $`C \in {\mathcal{A}}`$, $`\Delta_i \colon C \to C^i`$ degree $`2-i`$ ($`i\ge2`$).
**Non-augmented cobar-construction** (AAL Def. 6.1.1, (6.1)–(6.2)): objects
$`C^{i+1}`$ in degree $`+i`$, degree $`1-k`$ maps $`d_{i(i+k)} \colon C^i\to C^{i+k}`$,

```math
\qquad\text{(6.1)}\quad d_{i(i+k)} := (-1)^{(i-1)(k+1)}\sum_{j=0}^{i-1}(-1)^{jk}\,
      \mathrm{Id}^{\,i-j-1}\otimes\Delta_{k+1}\otimes\mathrm{Id}^{\,j},
```

i.e. the *same formula as (3.1)* with $`m \rightsquigarrow \Delta`$, but arrows
reversed ($`\underset{{\text{deg.0}}}{C} \xrightarrow{\Delta_2} C^2 \rightrightarrows C^3 \to \cdots`$ with higher maps $`\Delta_3`$, $`-C\Delta_3-\Delta_3C`$, …).

**Definition (AAL Def. 6.1.2).** $`(C,\Delta_i)`$ is an $`A_{\infty}`$-*coalgebra*
if $`{B^{{\text{na}}}_\infty}(C)`$ is a twisted complex (over $`{\mathcal{A}}`$, relative to fixed $`{\mathcal{B}}`$).

**Morphisms** (AAL §6.1): $`f_i \colon C \to D^i`$ degree $`1-i`$; cobar-construction
$`B_\infty(f_\bullet)`$ has $`C^i \to D^{i+k}`$ components
$`\sum_{t_1+\dots+t_i=i+k}(\pm)\,f_{t_1}\otimes\dots\otimes f_{t_i}`$
(same sign as algebra case). ⚠️ Expected failure with no Homotopy Lemma:
$`f_1`$ a homotopy equivalence in $`{\mathcal{A}}`$ need *not* imply $`f_\bullet`$ is one of
coalgebras (contrast Lefèvre Cor. 1.3.1.3); likewise $`D(C)\simeq D(D)`$ needs
the perfect-free-comodules hypothesis of §12 (AAL §6.6).

## 11. $`A_{\infty}`$-comodules and bicomodules (AAL §§6.2–6.3)

Right: $`G \in {\mathcal{A}}`$, $`r_i \colon G \to G\otimes C^{i-1}`$ degree $`2-i`$.
**Right cobar-construction** (AAL Def. 6.2.1, (6.3)): objects $`G\otimes C^i`$ in
degree $`+i`$,

```math
\qquad\text{(6.3)}\quad d_{i(i+k)} := (-1)^{(i-1)(k+1)}
   \Bigl(\sum_{j=0}^{i-2}(-1)^{jk}\mathrm{Id}^{i-j-1}\otimes\Delta_{k+1}\otimes\mathrm{Id}^j
   + (-1)^{(i-1)k} r_{k+1}\otimes\mathrm{Id}^{i-1}\Bigr).
```

Left: $`r_i \colon G \to C^{i-1}\otimes G`$ (AAL (6.4)):

```math
\qquad\text{(6.4)}\quad d_{i(i+k)} := (-1)^{(i-1)(k+1)}
   \Bigl(\sum_{j=1}^{i-1}(-1)^{jk}\mathrm{Id}^{i-j-1}\otimes\Delta_{k+1}\otimes\mathrm{Id}^j
   + \mathrm{Id}^{i-1}\otimes r_{k+1}\Bigr).
```

$`(G,r_i)`$ is a **right/left $`A_{\infty}`$-$`C`$-comodule** if $`B_\infty(G)`$ is a
twisted complex. Morphisms: $`f_i \colon G \to H\otimes C^{i-1}`$
(resp. $`C^{i-1}\otimes H`$) of degree $`j-i+1`$; cobar components
$`(-1)^{j(i-1)}f_{k+1}\otimes\mathrm{Id}^{i-1}`$
(resp. $`(-1)^{(j+k)(i-1)}\mathrm{Id}^{i-1}\otimes f_{k+1}`$) — note the left-side
formula in the paper writes $`A^{i-1}\otimes G \to C^{i+k-1}\otimes H`$,
an evident typo for $`C^{i-1}\otimes G`$. DG categories $`{{\mathbf{coNod}_{\infty}}\text{-}C}`$, $`{C\text{-}{\mathbf{coNod}_{\infty}}}`$
(same pattern as §5: homs = $`A_{\infty}`$-morphisms, differential/composition
from cobar-constructions, strict identities).

**Bicomodules** (AAL §6.3): $`r_{ij} \colon M \to C^i\otimes M\otimes D^j`$
degree $`1-i-j`$ ($`i+j\ge1`$); cobar bicomplex with (AAL (6.5))

```math
\qquad\text{(6.5)}\quad (-1)^{(i+j)(k+1)}\sum_{r=0}^{i+j}(-1)^{rk}\,
      \mathrm{Id}^{i+j-r}\otimes(\Delta r\Theta)_{k+1}\otimes\mathrm{Id}^r,
```

DG category $`{C\text{-}{\mathbf{coNod}_{\infty}}\text{-}D}`$ with morphism components
$`(-1)^{i(l+m)+k(i+j)}\mathrm{Id}^i\otimes f_{l,m}\otimes\mathrm{Id}^j`$.

**Free comodules**: the mirror of §7 — the free comodule on $`E`$ is $`EC`$
(with coaction from $`\Delta`$); free/forgetful become the **Forgetful–Free
homotopy adjunction** (direction reversed vs. algebras), AAL §6.4.

## 12. Counitality, co-Kleisli, derived category of a coalgebra (AAL §§6.4–6.5)

- $`H`$-/homotopy/strong-homotopy/bicomodule-homotopy counitality are defined
  **by duality with §§8–9** (AAL §6.4; the paper writes out only consequences).
  Dual dictionary: unit $`\eta \colon \mathrm{Id}\to A`$ ↔ counit $`\varepsilon`$;
  $`\mu_2\circ\eta A`$, $`\mu_2\circ A\eta`$ ↔ the two $`\Delta_2`$-counit maps;
  $`{{\mathbf{Nod}_{\infty}}\text{-}A}`$/$`{A\text{-}{\mathbf{Nod}_{\infty}}}`$ lifts ↔ $`{{\mathbf{coNod}_{\infty}}\text{-}C}`$/$`{C\text{-}{\mathbf{coNod}_{\infty}}}`$ lifts;
  bimodule homotopy unitality ($`{\tilde{\eta}} \colon \mathrm{Id}\to A`$ in $`{A\text{-}{\mathbf{Nod}_{\infty}}\text{-}A}`$) ↔
  **bicomodule homotopy counitality** of $`C`$.
- No TFAE theorem: without the Homotopy Lemma only
  *homotopy counital $`\iff`$ $`H`$-counital* (for strongly homotopy counital $`C`$)
  survives (AAL §6.4 Prop.).
- **co-Kleisli category** (AAL §6.4 Def.): $`\hom_{{\mathrm{co}\mathcal{K}\mathcal{S}(C)}}(G,H) =   \hom_{{\mathcal{A}}}(GC,H)`$,

```math
\qquad\text{(6.6)}\quad m_n^{{\mathrm{co}\mathcal{K}\mathcal{S}(C)}}(\alpha_1,\dots,\alpha_n) =
      \alpha_n \circ \cdots \circ (\alpha_2 C^{n-2}) \circ
      (\alpha_1 C^{n-1}) \circ G_1\Delta_n.
```

  $`f_\bullet \colon \mathrm{co}\mathcal{K}\mathcal{S}(C) \to \mathbf{Free}(C)`$ is a quasi-equivalence for
  strongly homotopy counital $`C`$.
- **Strongly $`H`$-counital** (AAL §6.4 Def.): cobar-construction null-homotopic
  **as a twisted complex over $`{{\mathbf{coNod}_{\infty}}\text{-}C}`$** (not just over $`{\mathcal{A}}`$); category
  $`{\mathbf{coNod}_{\infty}^{shu}\text{-}C}`$. This is what yields cobar-resolutions by free comodules.
- **Lemma (AAL Lemma 6.4.2):** for bicomodule homotopy counital $`C`$,
  strongly homotopy counital $`\iff`$ strongly $`H`$-counital; free comodules are
  strongly homotopy counital.
- **Coalgebra Homotopy Lemma (AAL Lemma 6.4.4):** for bicomodule homotopy
  counital $`C`$, inside $`{\mathbf{coNod}_{\infty}^{shu}\text{-}C}`$: acyclic $`\iff`$ null-homotopic (via
  Forgetful–Free adjunction: $`\hom_C((G,r),HC)\simeq\hom_{{\mathcal{A}}}(G,H)\simeq0`$,
  frees generate $`D(C)`$); twisted-complex version; $`f_\bullet`$ a homotopy
  equivalence iff $`f_1`$ is.
- **Derived category** (AAL §6.5): $`D(C)`$ = cocomplete triangulated hull of
  $`H^0({\mathbf{coNod}_{\infty}^{shu}\text{-}C})`$ in $`H^0({{\mathbf{coNod}_{\infty}}\text{-}C}^{{\mathcal{B}}})`$; $`D_c(C)`$ = compacts; generated by
  free comodules.
- **Perfect-free-comodules hypothesis** (AAL §6.5): free comodules on perfects
  are perfect. Then $`D_c(C) \simeq D_c(\mathbf{Free}_S\text{-}C) \simeq   D_c(\mathrm{co}\mathcal{K}\mathcal{S}_S(C))`$` (AAL Thm. 6.5.1). Holds if `$C$ has a homotopy right
  adjoint $`A`$ in $`{\mathcal{A}}`$ (Lemma 6.5.2 — the key finiteness input for §13).
- **Positselski comparison** (AAL §6.6): for a DG coalgebra over $`{\mathbf{Mod}\text{-}k}`$,
  $`h`$-injective DG comodules = strongly homotopy counital ones; $`D(C)`$ =
  Positselski's derived category of the first kind
  (*Two kinds of derived categories…*, §2.4).

## 13. Module–comodule correspondence (AAL §7)

**Definition — homotopy adjoint algebra and coalgebra** (AAL Def. 7.1.1):
$`(C,\Delta)`$ and $`(A,m)`$ are *homotopy adjoint* if there are
$`\eta_i \colon \mathrm{Id} \to C^iA`$ and $`\epsilon_i \colon A^iC \to \mathrm{Id}`$,
both degree $`1-i`$, such that

1. $`\eta_1`$, $`\epsilon_1`$ are the unit/counit of a homotopy adjunction of
   $`C \dashv A`$ as objects of $`{\mathcal{A}}`$;
2. the $`\eta_i`$ are the $`\mathrm{Id} \to C^iA`$ differentials of a twisted complex
   (AAL (7.1)) whose $`C^{i-1}A \to C^{k+i-1}A`$ differentials are
   $`(-1)^{(i-1)(k+1)}(\sum_{j\ge1}(-1)^{jk}C^{i-j-1}\Delta_{k+1}C^{j-1}A +    C^{i-1}r_{k+1})`$ with
   $`r_{k+1} = \sum_{k_1+\dots+k_n=k} C^k m_{n+1}\circ\cdots\circ\eta_{k_1}A    \colon A \to C^kA`$ — i.e. $`\mathrm{Id}\oplus A`$ with a $`C`$-comodule–$`A`$-module
   structure extending $`A`$'s, $`\mathrm{Id}`$ carrying the zero structure;
3. dually, the $`\epsilon_i`$ give $`C`$ an $`A`$-module–$`C`$-comodule structure
   via $`p_{k+1} = \sum \epsilon_{k_n}C\circ\cdots\circ A^i\Delta_n    \colon A^kC \to C`$ (AAL §7.1).

Strict case: for strict $`(A,\mu)`$, $`(C,\Delta)`$ genuinely adjoint via
$`(\eta,\epsilon)`$, the compatibility is that
$`q = C\mu\circ\eta A \colon A \to CA`$ is a $`C`$-coaction commuting with $`\mu`$
(AAL (7.2)) and $`p = \epsilon C\circ A\Delta \colon AC \to C`$ is an $`A`$-action
commuting with $`\Delta`$ (AAL (7.3)); tensoring/cotensoring then gives
$`{\mathbf{coMod}\text{-}C \simeq \mathbf{Mod}\text{-}A}`$. $`\eta_2`$/$`\epsilon_2`$ are the
homotopies making (7.2)/(7.3) commute up to homotopy (AAL (7.4)).

**Proposition (AAL Prop. 7.1.2).** For a homotopy adjoint triple
$`(L,F,R)`$ in $`{\mathcal{A}}`$, $`(LF, L\eta_lF)`$ and $`(RF, R\epsilon_rF)`$ are a strict
coalgebra / strict algebra, strongly homotopy (co)unital, and homotopy
adjoint with explicit higher $`\eta_i, \epsilon_i`$ built from the adjunction
homotopies $`h^{r/l}_{F}, h^{r/l}_{R}, h^l_L`$. (Remark: not automatically
*bi*module homotopy (co)unital — needs $`Rh^r_F \simeq h^r_RF`$.)

**Theorem — Module–Comodule Correspondence (AAL Thm. 7.2.1).**
Let $`A`$ be strongly homotopy unital, $`C`$ bicomodule homotopy counital, and
$`C \dashv A`$ homotopy adjoint as above. Then

```math
D_c(C) \simeq D_c(A),
```

via $`D_c(A) \simeq D_c(\mathcal{K}\mathcal{S}_S(A))`$ (§9), $`D_c(C) \simeq D_c(\mathrm{co}\mathcal{K}\mathcal{S}_S(C))`$ (§12), and the $`A_{\infty}`$-quasi-equivalence
$`E_\bullet \colon \mathrm{co}\mathcal{K}\mathcal{S}_S(C) \to \mathcal{K}\mathcal{S}_S(A)`$ ($`E = \mathrm{Id}`$ on objects):

```math
\qquad\text{(7.5)}\quad E_n(\alpha_n\otimes\dots\otimes\alpha_1) =
   \alpha_nA \circ \cdots \circ (\alpha_2C^{n-2}A) \circ
   (\alpha_1C^{n-1}A) \circ F_1\eta_n,
```

a quasi-equivalence since $`E_1 = (-)\!A\circ\eta_1`$ is one by the homotopy
adjunction. Application (AAL §8.7, Thm. 8.7.x): for an adjoint triple of
enhanced exact functors, $`D_c(RF) \simeq D_c(LF)`$ — the DG Barr–Beck input.

## 14. Pointers for the Lean formalization

- **Formalize (3.4) as the algebra predicate**, not the full twisted-complex
  condition: Prop. 3.1.5 says they are equivalent, and (3.4) is finitary per
  degree. Same for morphisms via (3.6), modules, comodules ((6.3)/(6.4)),
  bicomodules. The twisted-complex packaging is then a *theorem*.
- **Prior art in Tau Ceti** (`TauCeti/Algebra/Homology/AInfinity/`): algebras
  (`Algebra/`, Stasheff identities, bar differentials, (co)augmented/completed
  bar), modules (`Module/Right/`: category, DG category, free, Yoneda,
  transfer), bimodules (`Bimodule/`), DG twisted complexes
  (`Algebra/Homology/DG/Twisted/`). Missing: everything with $`m_1`$-free
  internal differentials (monoidal-DG setting), the $`\mu`$/$`\pi`$ lifts,
  bar-resolution + $`\rho`$, all unitality above weak, Kleisli/co-Kleisli,
  and the entire coalgebra/comodule side (§§10–12) plus §13.
- **Open gaps / things the paper does not spell out** (Lean work must fill or
  flag with `sorry` + issue per AGENTS.md): the bicomplex sign-twist
  identification in Thm. 3.3.4; the $`\chi`$ lift construction (§4.2, Def. 4.2.2);
  Chi–Rho Lemma proof details; the dualized statements of §6.4 left "to the
  reader" (use the §§8–9 dictionary above); the $`A_{\infty}`$-tensor/cotensor
  formalism bypassed in Thm. 7.2.1's proof.
- **Examples** (AAL §8, for later test cases): strict associative algebras
  (§8.1), DG/$`A_{\infty}`$-algebras and categories (§§8.2–8.3), weak
  Eilenberg–Moore / $`A_{\infty}`$-monads (§§8.4–8.5: an $`A_{\infty}`$-monad is an
  $`A_{\infty}`$-algebra in endofunctors; modules = the evident notion),
  $`A_{\infty}`$-modules over $`\mathrm{Id}`$ (§8.5), enhanced monads over enhanced
  triangulated categories (§8.6), adjunction monads/comonads (§8.7).
