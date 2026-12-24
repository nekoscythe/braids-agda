{-
Checking the matrices of Sati and Schreiber by computation.

H. Sati and U. Schreiber, "Fractional Quantum Hall Anyons via the Algebraic
Topology of Surplus Flux Quanta", arXiv:2505.22144.  The equation and proposition
numbers below are theirs.

Each statement below is a claim from the paper about explicit matrices.  Agda
checks it by computing both sides with exact numbers (Braids.Cyclotomic), for the
values of K listed.  A general K would need a proof by hand; these are checks of
examples, and each one is a real equation between the matrices.

Some matrices in the paper have a factor  1/√K  or  1/2.  We use the matrix
without the factor and put the factor into the equation:  Ŝ = S̃ / √K, so Ŝ⁴ = 1
becomes  S̃⁴ = K².

   1.  The torus, Prop. 3.38            K = 2, 4, 6, 12
   2.  The torus with aa-spin, Prop. 3.43   K = 2, 3, 6, several p, both s
   3.  Three punctures, Prop. 3.71 and Rem. 3.72
   4.  The annulus, Lemma 3.68
-}
module Braids.SatiSchreiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Bool using (Bool ; true ; false)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Int using (ℤ ; pos ; negsuc)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _∸_)
  renaming (_·_ to _*_ ; _+_ to _⊹_)
open import Cubical.Data.Nat.Order using (_<_ ; <-split ; ¬-<-zero)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr)
open import Cubical.Data.Unit using (Unit ; tt)
open import Cubical.Algebra.CommRing using (CommRing→Ring)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Data.List using (List ; [] ; _∷_ ; foldr ; map ; tail)
open import Cubical.Relation.Nullary using (Dec ; yes ; no ; ¬_)

open import Braids.Cyclotomic
open import Braids.MatrixLists
open MatrixLists ring

private
  same? : (A B : Matrix) → Dec (A ≡ B)
  same? = sameMatrix? sameNumber?

  different? : (A B : Matrix) → Dec (¬ (A ≡ B))
  different? A B with same? A B
  ... | yes p = no λ ¬p → ¬p p
  ... | no ¬p = yes ¬p

  sameN? : (a b : Number) → Dec (a ≡ b)
  sameN? = sameNumber?

  if_then_else_ : {A : Type} → Bool → A → A → A
  if true then a else _ = a
  if false then _ else b = b

  num : ℕ → Number
  num n = ⌜ pos n ⌝

  sum : List Number → Number
  sum = foldr _+_ 0r

  𝟙 : ℕ → Matrix
  𝟙 = identity

  † : Matrix → Matrix
  † = adjoint bar

  open RingTheory (CommRing→Ring ring) using (0RightAnnihilates)

-- Every element of a list has a property.
All : {X : Type} → (X → Type) → List X → Type
All P [] = Unit
All P (M ∷ Ms) = P M × All P Ms

all? : {X : Type} {P : X → Type} → (∀ M → Dec (P M)) → ∀ Ms → Dec (All P Ms)
all? d [] = yes tt
all? d (M ∷ Ms) = d M && all? d Ms

mapAll : {X : Type} {P Q : X → Type} → (∀ {M} → P M → Q M) → ∀ {Ms} → All P Ms → All Q Ms
mapAll f {[]} _ = tt
mapAll f {M ∷ Ms} (p , ps) = f p , mapAll f ps

-- ---------------------------------------------------------------------------
-- 1. The torus, Prop. 3.38
-- ---------------------------------------------------------------------------

{-
K is even and  ζ = exp(πi/K) = z^e  with  e = 12/K.  On  |0⟩ … |K-1⟩:

    U |n⟩ = ζ^(2n) |n⟩             V |n⟩ = |n+1 mod K⟩
    Ŝ |n⟩ = (1/√K) Σₘ ζ^(2nm) |m⟩  T̂ |n⟩ = (1/c) ζ^(n²) |n⟩,    c = exp(πi/12) = z

The relations of SL₂(ℤ), (32):  Ŝ⁴ = 1,  Ŝ²(T̂Ŝ) = (T̂Ŝ)Ŝ²,  (T̂Ŝ)³ = 1, and the
action on U and V from the proof:  V⁻¹Ŝ = ŜU,  UŜ = ŜV,  UT̂ = T̂U,  ζVUT̂ = T̂V.
The number c is a cube root of the Gauss sum (98):  c³ = (1/√K) Σₙ ζ^(n²).

With  S̃ = √K Ŝ  and  T̃ = c T̂  the equations become the ones below.  The square
root of K is the number r.
-}
module Torus (K e : ℕ) (r : Number) where
  ζ^ : ℕ → Number
  ζ^ k = z^ (e * k)

  U V S̃ T̃ : Matrix
  U = diagonal K λ n → ζ^ (2 * n)
  V = matrix K λ m n → if m == ((n ⊹ 1) mod K) then 1r else 0r
  S̃ = matrix K λ m n → ζ^ (2 * n * m)
  T̃ = diagonal K λ n → ζ^ (n * n)

  -- My addition, not in the paper: the braid group on three strands maps to
  -- SL₂(ℤ) by  σ₀ ↦ T,  σ₁ ↦ S T S⁻¹,  so these are braid gates too.
  L̃ : Matrix
  L̃ = S̃ ⋆ T̃ ⋆ † S̃

  record Claims : Type where
    field
      root      : r · r ≡ num K
      gauss     : sum (map (λ n → ζ^ (n * n)) (upTo K)) ≡ z^ 3 · r
      Heisenberg : U ⋆ V ≡ ζ^ 2 • (V ⋆ U)
      S⁴        : S̃ ^ 4 ≡ num (K * K) • 𝟙 K
      S²-TS     : S̃ ^ 2 ⋆ (T̃ ⋆ S̃) ≡ (T̃ ⋆ S̃) ⋆ S̃ ^ 2
      TS³       : (T̃ ⋆ S̃) ^ 3 ≡ (z^ 3 · num K · r) • 𝟙 K
      S-on-U    : V ⋆ S̃ ⋆ U ≡ S̃
      S-on-V    : U ⋆ S̃ ≡ S̃ ⋆ V
      T-on-U    : U ⋆ T̃ ≡ T̃ ⋆ U
      T-on-V    : ζ^ 1 • (V ⋆ U ⋆ T̃) ≡ T̃ ⋆ V
      S-unitary : S̃ ⋆ † S̃ ≡ num K • 𝟙 K
      T-unitary : T̃ ⋆ † T̃ ≡ 𝟙 K
      braid     : num K • (T̃ ⋆ L̃ ⋆ T̃) ≡ L̃ ⋆ T̃ ⋆ L̃

  claims? : Dec Claims
  claims? = toClaims
    (sameN? (r · r) (num K)
    && sameN? (sum (map (λ n → ζ^ (n * n)) (upTo K))) (z^ 3 · r)
    && same? (U ⋆ V) (ζ^ 2 • (V ⋆ U))
    && same? (S̃ ^ 4) (num (K * K) • 𝟙 K)
    && same? (S̃ ^ 2 ⋆ (T̃ ⋆ S̃)) ((T̃ ⋆ S̃) ⋆ S̃ ^ 2)
    && same? ((T̃ ⋆ S̃) ^ 3) ((z^ 3 · num K · r) • 𝟙 K)
    && same? (V ⋆ S̃ ⋆ U) S̃
    && same? (U ⋆ S̃) (S̃ ⋆ V)
    && same? (U ⋆ T̃) (T̃ ⋆ U)
    && same? (ζ^ 1 • (V ⋆ U ⋆ T̃)) (T̃ ⋆ V)
    && same? (S̃ ⋆ † S̃) (num K • 𝟙 K)
    && same? (T̃ ⋆ † T̃) (𝟙 K)
    && same? (num K • (T̃ ⋆ L̃ ⋆ T̃)) (L̃ ⋆ T̃ ⋆ L̃))
    where
    toClaims : Dec _ → Dec Claims
    toClaims (yes (a , b , c , d , e , f , g , h , i , j , k , l , m)) =
      yes record { root = a ; gauss = b ; Heisenberg = c ; S⁴ = d ; S²-TS = e
                 ; TS³ = f ; S-on-U = g ; S-on-V = h ; T-on-U = i ; T-on-V = j
                 ; S-unitary = k ; T-unitary = l ; braid = m }
    toClaims (no ¬c) = no λ c → ¬c (Claims.root c , Claims.gauss c , Claims.Heisenberg c
      , Claims.S⁴ c , Claims.S²-TS c , Claims.TS³ c , Claims.S-on-U c , Claims.S-on-V c
      , Claims.T-on-U c , Claims.T-on-V c , Claims.S-unitary c , Claims.T-unitary c
      , Claims.braid c)

torus-2 : Torus.Claims 2 6 √2
torus-2 = fromYes (Torus.claims? 2 6 √2) refl

torus-4 : Torus.Claims 4 3 (num 2)
torus-4 = fromYes (Torus.claims? 4 3 (num 2)) refl

torus-6 : Torus.Claims 6 2 √6
torus-6 = fromYes (Torus.claims? 6 2 √6) refl

-- ---------------------------------------------------------------------------
-- 2. The torus with aa-spin structure, Prop. 3.43
-- ---------------------------------------------------------------------------

{-
Here  ζ = exp(πip/K), p̃ = p for odd p and p + K for even p, and ξ = exp(πip̃/K).
For s = 0 or 1, on |0⟩ … |K-1⟩, (106):

    U |n⟩ = ξ^(2n+s) |n⟩
    V |n⟩ = |n+1⟩,  except  V |K-1⟩ = (-1)^s |0⟩
    Ŝ |n⟩ = (1/√K) Σₘ ξ^(2(n+s/2)(m+s/2)) |m⟩
    Q |n⟩ = exp(-πi/6) ξ^(2(n+s/2)²) |n⟩          (Q is the operator of T²)

The claims of the proposition and its proof:  ξ² = ζ²,  UV = ξ²VU,
U^K = V^K = (-1)^s,  Ŝ⁴ = 1,  Ŝ²Q = QŜ²,  ŜU = V⁻¹Ŝ,  ŜV = UŜ,  QU = UQ,
QV = ξ⁻²U²VQ,  the four operators are unitary, and
Ŝ² |n⟩ = |-n mod K⟩  for s = 0  and  - |K-1-n⟩  for s = 1.

Fractional powers of ξ need a 4K-th root of unity, so K divides 6 here and
d = 6/K.  Then  ξ^(k/2) = z^(d p̃ k).  A negative power  z^(-k)  is  z^(23 k).
-}
module Torus-aa (K d p p̃ s : ℕ) where
  ξ½ : ℕ → Number
  ξ½ k = z^ (d * p̃ * k)

  sign : Number
  sign = z^ (12 * s)

  U V S̃ Q Ŝ² : Matrix
  U = diagonal K λ n → ξ½ (2 * (2 * n ⊹ s))
  V = matrix K λ m n →
    if m == suc n then 1r else if (m == 0) and (suc n == K) then sign else 0r
    where
    _and_ : Bool → Bool → Bool
    true and b = b
    false and _ = false
  S̃ = matrix K λ m n → ξ½ ((2 * n ⊹ s) * (2 * m ⊹ s))
  Q = diagonal K λ n → z^ 22 · ξ½ ((2 * n ⊹ s) * (2 * n ⊹ s))
  Ŝ² = matrix K λ m n →
    if (s == 0) then (if m == ((K ∸ n) mod K) then 1r else 0r)
                else (if m == (K ∸ suc n) then - 1r else 0r)

  -- The claims, in this order.
  Claims : Type
  Claims =
      (ξ½ 4 ≡ z^ (4 * d * p))                          -- ξ² = ζ²
    × (U ⋆ V ≡ ξ½ 4 • (V ⋆ U))                         -- UV = ξ² VU
    × (U ^ K ≡ sign • 𝟙 K)                             -- U^K = (-1)^s
    × (V ^ K ≡ sign • 𝟙 K)                             -- V^K = (-1)^s
    × (S̃ ^ 4 ≡ num (K * K) • 𝟙 K)                      -- Ŝ⁴ = 1
    × (S̃ ^ 2 ≡ num K • Ŝ²)                             -- the formula for Ŝ²
    × (S̃ ^ 2 ⋆ Q ≡ Q ⋆ S̃ ^ 2)                          -- Ŝ²Q = QŜ²
    × (V ⋆ S̃ ⋆ U ≡ S̃)                                  -- ŜU = V⁻¹Ŝ
    × (S̃ ⋆ V ≡ U ⋆ S̃)                                  -- ŜV = UŜ
    × (Q ⋆ U ≡ U ⋆ Q)                                  -- QU = UQ
    × (Q ⋆ V ≡ ξ½ (23 * 4) • (U ⋆ U ⋆ V ⋆ Q))          -- QV = ξ⁻² U²V Q
    × (S̃ ⋆ † S̃ ≡ num K • 𝟙 K)                          -- Ŝ is unitary
    × (Q ⋆ † Q ≡ 𝟙 K)                                  -- Q is unitary
    × (U ⋆ † U ≡ 𝟙 K)                                  -- U is unitary
    × (V ⋆ † V ≡ 𝟙 K)                                  -- V is unitary

  claims? : Dec Claims
  claims? =
       sameN? (ξ½ 4) (z^ (4 * d * p))
    && same? (U ⋆ V) (ξ½ 4 • (V ⋆ U))
    && same? (U ^ K) (sign • 𝟙 K)
    && same? (V ^ K) (sign • 𝟙 K)
    && same? (S̃ ^ 4) (num (K * K) • 𝟙 K)
    && same? (S̃ ^ 2) (num K • Ŝ²)
    && same? (S̃ ^ 2 ⋆ Q) (Q ⋆ S̃ ^ 2)
    && same? (V ⋆ S̃ ⋆ U) S̃
    && same? (S̃ ⋆ V) (U ⋆ S̃)
    && same? (Q ⋆ U) (U ⋆ Q)
    && same? (Q ⋆ V) (ξ½ (23 * 4) • (U ⋆ U ⋆ V ⋆ Q))
    && same? (S̃ ⋆ † S̃) (num K • 𝟙 K)
    && same? (Q ⋆ † Q) (𝟙 K)
    && same? (U ⋆ † U) (𝟙 K)
    && same? (V ⋆ † V) (𝟙 K)

-- (K , p , p̃):  (2,1,1), (3,1,1), (3,2,5), (6,1,1), (6,5,5); and s = 0, 1.
aa-2-1-s0 : Torus-aa.Claims 2 3 1 1 0
aa-2-1-s0 = fromYes (Torus-aa.claims? 2 3 1 1 0) refl
aa-2-1-s1 : Torus-aa.Claims 2 3 1 1 1
aa-2-1-s1 = fromYes (Torus-aa.claims? 2 3 1 1 1) refl
aa-3-1-s0 : Torus-aa.Claims 3 2 1 1 0
aa-3-1-s0 = fromYes (Torus-aa.claims? 3 2 1 1 0) refl
aa-3-1-s1 : Torus-aa.Claims 3 2 1 1 1
aa-3-1-s1 = fromYes (Torus-aa.claims? 3 2 1 1 1) refl
aa-3-2-s0 : Torus-aa.Claims 3 2 2 5 0
aa-3-2-s0 = fromYes (Torus-aa.claims? 3 2 2 5 0) refl
aa-3-2-s1 : Torus-aa.Claims 3 2 2 5 1
aa-3-2-s1 = fromYes (Torus-aa.claims? 3 2 2 5 1) refl
aa-6-1-s0 : Torus-aa.Claims 6 1 1 1 0
aa-6-1-s0 = fromYes (Torus-aa.claims? 6 1 1 1 0) refl
aa-6-1-s1 : Torus-aa.Claims 6 1 1 1 1
aa-6-1-s1 = fromYes (Torus-aa.claims? 6 1 1 1 1) refl
aa-6-5-s0 : Torus-aa.Claims 6 1 5 5 0
aa-6-5-s0 = fromYes (Torus-aa.claims? 6 1 5 5 0) refl
aa-6-5-s1 : Torus-aa.Claims 6 1 5 5 1
aa-6-5-s1 = fromYes (Torus-aa.claims? 6 1 5 5 1) refl

-- ---------------------------------------------------------------------------
-- 3. Three punctures: the gates of Sym₃, Prop. 3.71 and Rem. 3.72
-- ---------------------------------------------------------------------------

{-
Sym₃ permutes v₁, v₂, v₃.  The paper picks the orthonormal basis

    a = (v₁ + v₂ - 2 v₃) / √6        b = (v₁ - v₂) / √2

of the plane  x₁ + x₂ + x₃ = 0  and says the permutations (213) and (231), in
one-line notation, act by

    Z = / 1   0 \             C = - / 1/2   -√3/2 \
        \ 0  -1 /                   \ √3/2   1/2  /

We take  A = √6 (a  b), the 3 by 2 matrix with columns (1, 1, -2) and
√3 (1, -1, 0), and the matrices 2Z and 2C, which have no fractions.  Then
"(231) acts by C" is the equation  P₂₃₁ A C = ... , that is  2 (P A) = A (2C).

Rem. 3.72 says  Z² = C³ = 1,  ZCZ = C⁻¹,  the six matrices C^j Z^ε are
distinct, and none but the identity is a multiple of the identity.

My addition: the transposition (132) acts by
Y = / -1/2  √3/2 \
    \ √3/2  1/2  /,  and Z, Y satisfy the braid relation ZYZ = YZY.  So
σ₀ ↦ Z,  σ₁ ↦ Y  sends braids on three strands to these six gates.
-}
module Sym₃ where
  -- The permutation s, in one-line notation, sends v_i to v_(s i).
  perm : ℕ → ℕ → ℕ → Matrix
  perm s₁ s₂ s₃ = matrix 3 λ m n → if m == image n then 1r else 0r
    where
    image : ℕ → ℕ
    image 0 = s₁ ∸ 1
    image 1 = s₂ ∸ 1
    image _ = s₃ ∸ 1

  A Z₂ C₂ Y₂ : Matrix
  A  = (1r ∷ √3 ∷ []) ∷ (1r ∷ - √3 ∷ []) ∷ (num 2 · - 1r ∷ 0r ∷ []) ∷ []
  Z₂ = (num 2 ∷ 0r ∷ []) ∷ (0r ∷ - num 2 ∷ []) ∷ []
  C₂ = (- 1r ∷ √3 ∷ []) ∷ (- √3 ∷ - 1r ∷ []) ∷ []
  Y₂ = (- 1r ∷ √3 ∷ []) ∷ (√3 ∷ 1r ∷ []) ∷ []

  -- 8 C^j Z^ε, made from 2C and 2Z.
  six : List Matrix
  six = num 8 • 𝟙 2
      ∷ num 4 • C₂
      ∷ num 2 • (C₂ ⋆ C₂)
      ∷ num 4 • Z₂
      ∷ num 2 • (C₂ ⋆ Z₂)
      ∷ C₂ ⋆ C₂ ⋆ Z₂ ∷ []

  -- Each matrix in the list is different from each later one.
  AllDifferent : List Matrix → Type
  AllDifferent [] = Unit
  AllDifferent (M ∷ Ms) = All (λ N → ¬ M ≡ N) Ms × AllDifferent Ms

  allDifferent? : (Ms : List Matrix) → Dec (AllDifferent Ms)
  allDifferent? [] = yes tt
  allDifferent? (M ∷ Ms) = all? (different? M) Ms && allDifferent? Ms

  -- A 2 by 2 matrix that is a number times the identity.
  IsScalar : Matrix → Type
  IsScalar M = Σ[ c ∈ Number ] M ≡ c • 𝟙 2

  private
    e00 e01 e11 : Matrix → Number
    e00 ((a ∷ _) ∷ _) = a
    e00 _ = 0r
    e01 ((_ ∷ b ∷ _) ∷ _) = b
    e01 _ = 0r
    e11 (_ ∷ (_ ∷ d ∷ _) ∷ _) = d
    e11 _ = 0r

  -- The test: an entry off the diagonal is not 0, or the diagonal entries differ.
  Witness : Matrix → Type
  Witness M = (¬ e01 M ≡ 0r) ⊎ (¬ e00 M ≡ e11 M)

  witness? : (M : Matrix) → Dec (Witness M)
  witness? M with sameN? (e01 M) 0r | sameN? (e00 M) (e11 M)
  ... | no ¬p | _ = yes (inl ¬p)
  ... | yes _ | no ¬q = yes (inr ¬q)
  ... | yes p | yes q = no λ { (inl ¬p) → ¬p p ; (inr ¬q) → ¬q q }

  notScalar : (M : Matrix) → Witness M → ¬ IsScalar M
  notScalar M (inl ¬p) (c , p) = ¬p (cong e01 p ∙ 0RightAnnihilates c)
  notScalar M (inr ¬q) (c , p) = ¬q (cong e00 p ∙ sym (cong e11 p))

  Claims : Type
  Claims =
      (transpose A ⋆ A ≡ num 6 • 𝟙 2)                  -- a and b are orthonormal
    × (num 2 • (perm 2 1 3 ⋆ A) ≡ A ⋆ Z₂)             -- (213) acts by Z
    × (num 2 • (perm 2 3 1 ⋆ A) ≡ A ⋆ C₂)             -- (231) acts by C
    × (Z₂ ⋆ Z₂ ≡ num 4 • 𝟙 2)                         -- Z² = 1
    × (C₂ ^ 3 ≡ num 8 • 𝟙 2)                          -- C³ = 1
    × (Z₂ ⋆ C₂ ⋆ Z₂ ⋆ C₂ ≡ num 16 • 𝟙 2)              -- ZCZ = C⁻¹
    × AllDifferent six                                -- six different gates
    × All Witness (tail six)                          -- only 1 is scalar
    × (num 2 • (perm 1 3 2 ⋆ A) ≡ A ⋆ Y₂)             -- (132) acts by Y
    × (Z₂ ⋆ Y₂ ⋆ Z₂ ≡ Y₂ ⋆ Z₂ ⋆ Y₂)                   -- the braid relation

  claims? : Dec Claims
  claims? =
       same? (transpose A ⋆ A) (num 6 • 𝟙 2)
    && same? (num 2 • (perm 2 1 3 ⋆ A)) (A ⋆ Z₂)
    && same? (num 2 • (perm 2 3 1 ⋆ A)) (A ⋆ C₂)
    && same? (Z₂ ⋆ Z₂) (num 4 • 𝟙 2)
    && same? (C₂ ^ 3) (num 8 • 𝟙 2)
    && same? (Z₂ ⋆ C₂ ⋆ Z₂ ⋆ C₂) (num 16 • 𝟙 2)
    && allDifferent? six
    && all? witness? (tail six)
    && same? (num 2 • (perm 1 3 2 ⋆ A)) (A ⋆ Y₂)
    && same? (Z₂ ⋆ Y₂ ⋆ Z₂) (Y₂ ⋆ Z₂ ⋆ Y₂)

sym₃ : Sym₃.Claims
sym₃ = fromYes Sym₃.claims? refl

-- Only the identity among the six gates is a multiple of the identity.
sym₃-not-scalar : All (λ M → ¬ Sym₃.IsScalar M) (tail Sym₃.six)
sym₃-not-scalar = mapAll (λ {M} → Sym₃.notScalar M) (fst (snd (snd (snd (snd (snd (snd (snd sym₃))))))))

-- ---------------------------------------------------------------------------
-- 4. The annulus, Lemma 3.68
-- ---------------------------------------------------------------------------

{-
For λ in U(1), ρ_λ sends the generator of ℤ to  D_λ = diag(λ⁻¹, λ)  and the
generator of ℤ₂ to the swap X.  This is a representation of  ℤ ⋊ ℤ₂  when
X² = 1  and  X D_λ X = D_λ⁻¹, and  ρ_λ ≅ ρ_λ⁻¹  by the same equation.  We check
it for the 24 roots of unity  λ = z^k.
-}
module Annulus where
  X : Matrix
  X = (0r ∷ 1r ∷ []) ∷ (1r ∷ 0r ∷ []) ∷ []

  D : ℕ → Matrix
  D k = diagonal 2 λ { 0 → z^ (23 * k) ; _ → z^ k }

  Claims : ℕ → Type
  Claims k = (X ⋆ X ≡ 𝟙 2) × (X ⋆ D k ⋆ X ≡ D (23 * k)) × (D k ⋆ D (23 * k) ≡ 𝟙 2)

  claims? : ∀ k → Dec (Claims k)
  claims? k = same? (X ⋆ X) (𝟙 2) && same? (X ⋆ D k ⋆ X) (D (23 * k))
           && same? (D k ⋆ D (23 * k)) (𝟙 2)

annulus : All Annulus.Claims (upTo 24)
annulus = fromYes (all? Annulus.claims? (upTo 24)) refl

-- ---------------------------------------------------------------------------
-- Printing
-- ---------------------------------------------------------------------------

-- Each entry as its terms  c · z^k  (see Braids.Cyclotomic).  For example
--
--     bin/agda-eval src/Braids/SatiSchreiber.agda "showMatrix Sym₃.C₂"
showMatrix : Matrix → List (List (List (ℤ × ℕ)))
showMatrix = map (map terms)
