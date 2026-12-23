{-
Adjacent swaps, and the proof that they generate the symmetric group.

COUNTING.  Throughout this development n is the number of GENERATORS, so there
are n+1 strands.  Generators are numbered by Fin n (0, ..., n-1) and strands by
Fin (suc n) (0, ..., n).  The generator i swaps the strands i and i+1.

ORDER OF COMPOSITION.  e ∙ₑ f (which is compEquiv e f, the multiplication of the
library's SymGroup) applies e first and f second.

No braids appear in this file.
-}
module Braids.AdjacentSwaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.List hiding (rec ; elim)
open import Cubical.Data.Nat hiding (elim)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Relation.Nullary

private variable
  n : ℕ

-- ---------------------------------------------------------------------------
-- When are two generators far apart, and when are they neighbours?
-- ---------------------------------------------------------------------------

-- Both conditions cover only i < j, and both compute to ⊤ or ⊥.
-- Far i j means i+2 ≤ j (Far≃), and Adj i j means j = i+1 (Adj≃).
Far Adj : Fin n → Fin n → Type
Far {suc n} (fsuc i) (fsuc j) = Far i j
Far {suc n} (fsuc i) fzero = ⊥
Far {suc n} fzero fzero = ⊥
Far {suc (suc n)} fzero (fsuc fzero) = ⊥
Far {suc (suc n)} fzero (fsuc (fsuc j)) = ⊤
Adj {suc n} (fsuc i) (fsuc j) = Adj i j
Adj {suc n} (fsuc i) fzero = ⊥
Adj {suc n} fzero fzero = ⊥
Adj {suc (suc n)} fzero (fsuc fzero) = ⊤
Adj {suc (suc n)} fzero (fsuc (fsuc j)) = ⊥

isPropFar : (i j : Fin n) → isProp (Far i j)
isPropFar {suc n} fzero fzero ()
isPropFar {suc (suc n)} fzero (fsuc fzero) ()
isPropFar {suc (suc n)} fzero (fsuc (fsuc j)) _ _ = refl
isPropFar {suc n} (fsuc i) fzero ()
isPropFar {suc n} (fsuc i) (fsuc j) = isPropFar i j

isPropAdj : (i j : Fin n) → isProp (Adj i j)
isPropAdj {suc n} fzero fzero ()
isPropAdj {suc (suc n)} fzero (fsuc fzero) _ _ = refl
isPropAdj {suc (suc n)} fzero (fsuc (fsuc j)) ()
isPropAdj {suc n} (fsuc i) fzero ()
isPropAdj {suc n} (fsuc i) (fsuc j) = isPropAdj i j

Far→≤ : (i j : Fin n) → Far i j → 2 + toℕ i ≤ toℕ j
Far→≤ {suc n} (fsuc i) (fsuc j) f = suc-≤-suc (Far→≤ i j f)
Far→≤ {suc (suc n)} fzero (fsuc (fsuc j)) _ = suc-≤-suc (suc-≤-suc zero-≤)

≤→Far : (i j : Fin n) → 2 + toℕ i ≤ toℕ j → Far i j
≤→Far {suc n} fzero fzero p = ⊥.rec (¬-<-zero p)
≤→Far {suc (suc n)} fzero (fsuc fzero) p = ⊥.rec (¬-<-zero (pred-≤-pred p))
≤→Far {suc (suc n)} fzero (fsuc (fsuc j)) _ = tt
≤→Far {suc n} (fsuc i) fzero p = ⊥.rec (¬-<-zero p)
≤→Far {suc n} (fsuc i) (fsuc j) p = ≤→Far i j (pred-≤-pred p)

Adj→≡ : (i j : Fin n) → Adj i j → toℕ j ≡ suc (toℕ i)
Adj→≡ {suc n} (fsuc i) (fsuc j) a = cong suc (Adj→≡ i j a)
Adj→≡ {suc (suc n)} fzero (fsuc fzero) _ = refl

≡→Adj : (i j : Fin n) → toℕ j ≡ suc (toℕ i) → Adj i j
≡→Adj {suc n} fzero fzero p = ⊥.rec (znots p)
≡→Adj {suc (suc n)} fzero (fsuc fzero) _ = tt
≡→Adj {suc (suc n)} fzero (fsuc (fsuc j)) p = ⊥.rec (snotz (injSuc p))
≡→Adj {suc n} (fsuc i) fzero p = ⊥.rec (znots p)
≡→Adj {suc n} (fsuc i) (fsuc j) p = ≡→Adj i j (injSuc p)

Far≃ : (i j : Fin n) → Far i j ≃ (2 + toℕ i ≤ toℕ j)
Far≃ i j = propBiimpl→Equiv (isPropFar i j) isProp≤ (Far→≤ i j) (≤→Far i j)

Adj≃ : (i j : Fin n) → Adj i j ≃ (toℕ j ≡ suc (toℕ i))
Adj≃ i j = propBiimpl→Equiv (isPropAdj i j) (isSetℕ _ _) (Adj→≡ i j) (≡→Adj i j)

-- The same two conditions without the restriction i < j, as in the textbook.

-- |i-j| ≥ 2
Distant : Fin n → Fin n → Type
Distant i j = (2 + toℕ i ≤ toℕ j) ⊎ (2 + toℕ j ≤ toℕ i)

-- |i-j| = 1
Neighbours : Fin n → Fin n → Type
Neighbours i j = (toℕ j ≡ suc (toℕ i)) ⊎ (toℕ i ≡ suc (toℕ j))

-- ---------------------------------------------------------------------------
-- The swap of i and i+1
-- ---------------------------------------------------------------------------

swapFun : Fin n → Fin (suc n) → Fin (suc n)
swapFun {suc n} fzero fzero = fsuc fzero
swapFun {suc n} fzero (fsuc fzero) = fzero
swapFun {suc n} fzero (fsuc (fsuc k)) = fsuc (fsuc k)
swapFun {suc n} (fsuc i) fzero = fzero
swapFun {suc n} (fsuc i) (fsuc k) = fsuc (swapFun i k)

-- These three lemmas say that swapFun i is what it claims to be.  As strands,
-- finj i is number i and fsuc i is number i+1.
toℕ-finj : (i : Fin n) → toℕ (finj i) ≡ toℕ i
toℕ-finj {suc n} fzero = refl
toℕ-finj {suc n} (fsuc i) = cong suc (toℕ-finj i)

swap-lower : (i : Fin n) → swapFun i (finj i) ≡ fsuc i
swap-lower {suc n} fzero = refl
swap-lower {suc n} (fsuc i) = cong fsuc (swap-lower i)

swap-upper : (i : Fin n) → swapFun i (fsuc i) ≡ finj i
swap-upper {suc n} fzero = refl
swap-upper {suc n} (fsuc i) = cong fsuc (swap-upper i)

swap-other : (i : Fin n) (k : Fin (suc n))
  → ¬ k ≡ finj i → ¬ k ≡ fsuc i → swapFun i k ≡ k
swap-other {suc n} fzero fzero k≢i _ = ⊥.rec (k≢i refl)
swap-other {suc n} fzero (fsuc fzero) _ k≢i+1 = ⊥.rec (k≢i+1 refl)
swap-other {suc n} fzero (fsuc (fsuc k)) _ _ = refl
swap-other {suc n} (fsuc i) fzero _ _ = refl
swap-other {suc n} (fsuc i) (fsuc k) k≢i k≢i+1 =
  cong fsuc (swap-other i k (λ p → k≢i (cong fsuc p)) (λ p → k≢i+1 (cong fsuc p)))

swap-involutive : (i : Fin n) (k : Fin (suc n)) → swapFun i (swapFun i k) ≡ k
swap-involutive {suc n} fzero fzero = refl
swap-involutive {suc n} fzero (fsuc fzero) = refl
swap-involutive {suc n} fzero (fsuc (fsuc k)) = refl
swap-involutive {suc n} (fsuc i) fzero = refl
swap-involutive {suc n} (fsuc i) (fsuc k) = cong fsuc (swap-involutive i k)

swap : Fin n → Fin (suc n) ≃ Fin (suc n)
swap i = isoToEquiv (iso (swapFun i) (swapFun i) (swap-involutive i) (swap-involutive i))

-- Swaps satisfy the two braid relations.
swap-commute : (i j : Fin n) → Far i j
  → ∀ k → swapFun j (swapFun i k) ≡ swapFun i (swapFun j k)
swap-commute {suc n} (fsuc i) (fsuc j) f fzero = refl
swap-commute {suc n} (fsuc i) (fsuc j) f (fsuc k) = cong fsuc (swap-commute i j f k)
swap-commute {suc (suc n)} fzero (fsuc (fsuc j)) _ fzero = refl
swap-commute {suc (suc n)} fzero (fsuc (fsuc j)) _ (fsuc fzero) = refl
swap-commute {suc (suc n)} fzero (fsuc (fsuc j)) _ (fsuc (fsuc k)) = refl

swap-braid : (i j : Fin n) → Adj i j
  → ∀ k → swapFun i (swapFun j (swapFun i k)) ≡ swapFun j (swapFun i (swapFun j k))
swap-braid {suc n} (fsuc i) (fsuc j) a fzero = refl
swap-braid {suc n} (fsuc i) (fsuc j) a (fsuc k) = cong fsuc (swap-braid i j a k)
swap-braid {suc (suc n)} fzero (fsuc fzero) _ fzero = refl
swap-braid {suc (suc n)} fzero (fsuc fzero) _ (fsuc fzero) = refl
swap-braid {suc (suc n)} fzero (fsuc fzero) _ (fsuc (fsuc fzero)) = refl
swap-braid {suc (suc n)} fzero (fsuc fzero) _ (fsuc (fsuc (fsuc k))) = refl

-- ---------------------------------------------------------------------------
-- Adjacent swaps generate every permutation
-- ---------------------------------------------------------------------------

-- The product of a list of generators, first entry applied first.
swapProduct : List (Fin n) → Fin (suc n) ≃ Fin (suc n)
swapProduct [] = idEquiv _
swapProduct (i ∷ w) = swap i ∙ₑ swapProduct w

swapProduct-++ : (v w : List (Fin n)) (k : Fin (suc n))
  → equivFun (swapProduct (v ++ w)) k ≡ equivFun (swapProduct w) (equivFun (swapProduct v) k)
swapProduct-++ [] w k = refl
swapProduct-++ (i ∷ v) w k = swapProduct-++ v w (swapFun i k)

-- Raising every generator by one gives a product that fixes strand 0 and acts
-- on the other strands as before.
raise : List (Fin n) → List (Fin (suc n))
raise = map fsuc

raise-zero : (w : List (Fin n)) → equivFun (swapProduct (raise w)) fzero ≡ fzero
raise-zero [] = refl
raise-zero (i ∷ w) = raise-zero w

raise-suc : (w : List (Fin n)) (k : Fin (suc n))
  → equivFun (swapProduct (raise w)) (fsuc k) ≡ fsuc (equivFun (swapProduct w) k)
raise-suc [] k = refl
raise-suc (i ∷ w) k = raise-suc w (swapFun i k)

-- A list of generators whose product sends strand 0 to strand j.
moveZeroTo : Fin (suc n) → List (Fin n)
moveZeroTo {n} fzero = []
moveZeroTo {suc n} (fsuc j) = fzero ∷ raise (moveZeroTo j)

moveZeroTo-correct : (j : Fin (suc n)) → equivFun (swapProduct (moveZeroTo j)) fzero ≡ j
moveZeroTo-correct {n} fzero = refl
moveZeroTo-correct {suc n} (fsuc j) =
  raise-suc (moveZeroTo j) fzero ∙ cong fsuc (moveZeroTo-correct j)

-- A permutation that fixes 0 restricts to the remaining points.
private
  fsuc-injective : {j k : Fin n} → Path (Fin (suc n)) (fsuc j) (fsuc k) → j ≡ k
  fsuc-injective p = toℕ-injective (injSuc (cong toℕ p))

  predecessor : (x : Fin (suc n)) → ¬ x ≡ fzero → Σ[ k ∈ Fin n ] fsuc k ≡ x
  predecessor fzero x≢0 = ⊥.rec (x≢0 refl)
  predecessor (fsuc k) _ = k , refl

  image : (e : Fin (suc n) ≃ Fin (suc n)) → equivFun e fzero ≡ fzero
    → (k : Fin n) → Σ[ j ∈ Fin n ] fsuc j ≡ equivFun e (fsuc k)
  image e e0 k = predecessor (equivFun e (fsuc k)) λ p →
    snotz (cong toℕ (sym (retEq e (fsuc k)) ∙ cong (invEq e) (p ∙ sym e0) ∙ retEq e fzero))

restrict : (e : Fin (suc n) ≃ Fin (suc n)) → equivFun e fzero ≡ fzero → Fin n ≃ Fin n
restrict {n} e e0 = isoToEquiv (iso (λ k → fst (image e e0 k)) (λ k → fst (image e⁻¹ e⁻¹0 k))
    (λ k → fsuc-injective (snd (image e e0 _) ∙ cong (equivFun e) (snd (image e⁻¹ e⁻¹0 k)) ∙ secEq e _))
    (λ k → fsuc-injective (snd (image e⁻¹ e⁻¹0 _) ∙ cong (invEq e) (snd (image e e0 k)) ∙ retEq e _)))
  where
  e⁻¹ = invEquiv e
  e⁻¹0 : invEq e fzero ≡ fzero
  e⁻¹0 = cong (invEq e) (sym e0) ∙ retEq e fzero

restrict-suc : (e : Fin (suc n) ≃ Fin (suc n)) (e0 : equivFun e fzero ≡ fzero) (k : Fin n)
  → fsuc (equivFun (restrict e e0) k) ≡ equivFun e (fsuc k)
restrict-suc e e0 k = snd (image e e0 k)

-- If w gives the restriction of e, then raise w gives e.
raise-restrict : (e : Fin (suc (suc n)) ≃ Fin (suc (suc n))) (e0 : equivFun e fzero ≡ fzero)
  (w : List (Fin n)) → swapProduct w ≡ restrict e e0
  → ∀ k → equivFun (swapProduct (raise w)) k ≡ equivFun e k
raise-restrict e e0 w p fzero = raise-zero w ∙ sym e0
raise-restrict e e0 w p (fsuc k) =
  raise-suc w k ∙ cong fsuc (funExt⁻ (cong equivFun p) k) ∙ restrict-suc e e0 k

-- THEOREM.  Every permutation of the n+1 strands is a product of adjacent
-- swaps, and the list of swaps is computed.
--
-- Induction on n.  Let r be the product that moves 0 to e(0).  Then e followed
-- by r⁻¹ fixes 0, so it restricts to a permutation of the other points, which is
-- a product by induction.  Follow that product by r to get e back.
adjacentSwapsGenerate : (e : Fin (suc n) ≃ Fin (suc n)) → Σ[ w ∈ List (Fin n) ] swapProduct w ≡ e
adjacentSwapsGenerate {zero} e = [] , equivEq (funExt λ k → isContr→isProp isContrSumFin1 _ _)
adjacentSwapsGenerate {suc n} e = raise w ++ m , equivEq (funExt correct)
  where
  m = moveZeroTo (equivFun e fzero)
  r = swapProduct m

  e' : Fin (suc (suc n)) ≃ Fin (suc (suc n))
  e' = e ∙ₑ invEquiv r

  e'0 : equivFun e' fzero ≡ fzero
  e'0 = cong (invEq r) (sym (moveZeroTo-correct (equivFun e fzero))) ∙ retEq r fzero

  induction = adjacentSwapsGenerate (restrict e' e'0)
  w = fst induction

  correct : ∀ k → equivFun (swapProduct (raise w ++ m)) k ≡ equivFun e k
  correct k = swapProduct-++ (raise w) m k ∙ cong (equivFun r) (raise-restrict e' e'0 w (snd induction) k) ∙ secEq r (equivFun e k)
