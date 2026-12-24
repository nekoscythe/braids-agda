{-
Matrices of any size, as lists of rows, for computing.

Entry (m , n) is row m, column n.  A matrix sends the basis vector |n⟩ to its
column n, so the product A ⋆ B means "first B, then A", as for operators.

These matrices are only computed with; no law about ⋆ is proved here.  A test
that two matrices are equal gives a real equation, because it compares every
entry exactly.
-}
module Braids.MatrixLists where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Structure
open import Cubical.Data.Bool using (Bool ; true ; false ; false≢true)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Unit using (Unit ; tt)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.List using (List ; [] ; _∷_ ; map ; length)
open import Cubical.Algebra.CommRing
open import Cubical.Relation.Nullary using (Discrete ; Dec ; yes ; no)

-- ---------------------------------------------------------------------------
-- Deciding
-- ---------------------------------------------------------------------------

isYes : {A : Type} → Dec A → Bool
isYes (yes _) = true
isYes (no _) = false

-- A test that answers yes gives a proof.
fromYes : {A : Type} (d : Dec A) → isYes d ≡ true → A
fromYes (yes a) _ = a
fromYes (no _) p = ⊥.rec (false≢true p)

infixr 4 _&&_

_&&_ : {A B : Type} → Dec A → Dec B → Dec (A × B)
yes a && yes b = yes (a , b)
no ¬a && _ = no (¬a ∘ fst)
yes _ && no ¬b = no (¬b ∘ snd)

private
  isCons : {A : Type} → List A → Type
  isCons [] = ⊥
  isCons (_ ∷ _) = Unit

  headOr : {A : Type} → A → List A → A
  headOr a [] = a
  headOr _ (b ∷ _) = b

  tailOf : {A : Type} → List A → List A
  tailOf [] = []
  tailOf (_ ∷ bs) = bs

sameList? : {A : Type} → Discrete A → Discrete (List A)
sameList? d [] [] = yes refl
sameList? d [] (_ ∷ _) = no λ p → subst isCons (sym p) tt
sameList? d (_ ∷ _) [] = no λ p → subst isCons p tt
sameList? d (a ∷ as) (b ∷ bs) = cases (d a b) (sameList? d as bs)
  where
  cases : Dec (a ≡ b) → Dec (as ≡ bs) → Dec (a ∷ as ≡ b ∷ bs)
  cases (yes p) (yes q) = yes (cong₂ _∷_ p q)
  cases (no ¬p) _ = no (¬p ∘ cong (headOr a))
  cases (yes _) (no ¬q) = no (¬q ∘ cong tailOf)

-- ---------------------------------------------------------------------------
-- Matrices
-- ---------------------------------------------------------------------------

upTo : ℕ → List ℕ
upTo n = go 0 n
  where
  go : ℕ → ℕ → List ℕ
  go k zero = []
  go k (suc n) = k ∷ go (suc k) n

_==_ : ℕ → ℕ → Bool
zero == zero = true
zero == suc _ = false
suc _ == zero = false
suc m == suc n = m == n

module MatrixLists (R : CommRing ℓ-zero) where
  open CommRingStr (snd R)

  Matrix : Type
  Matrix = List (List ⟨ R ⟩)

  sameMatrix? : Discrete ⟨ R ⟩ → Discrete Matrix
  sameMatrix? d = sameList? (sameList? d)

  -- The K by K matrix with entry  f m n  in row m, column n.
  matrix : ℕ → (ℕ → ℕ → ⟨ R ⟩) → Matrix
  matrix K f = map (λ m → map (f m) (upTo K)) (upTo K)

  diagonal : ℕ → (ℕ → ⟨ R ⟩) → Matrix
  diagonal K f = matrix K λ m n → if m == n then f n else 0r
    where
    if_then_else_ : Bool → ⟨ R ⟩ → ⟨ R ⟩ → ⟨ R ⟩
    if true then a else _ = a
    if false then _ else b = b

  identity : ℕ → Matrix
  identity K = diagonal K λ _ → 1r

  private
    dot : List ⟨ R ⟩ → List ⟨ R ⟩ → ⟨ R ⟩
    dot (a ∷ as) (b ∷ bs) = a · b + dot as bs
    dot _ _ = 0r

    cons-each : List ⟨ R ⟩ → Matrix → Matrix
    cons-each (a ∷ as) (r ∷ rs) = (a ∷ r) ∷ cons-each as rs
    cons-each _ _ = []

  transpose : Matrix → Matrix
  transpose [] = []
  transpose (r ∷ []) = map (_∷ []) r
  transpose (r ∷ rs@(_ ∷ _)) = cons-each r (transpose rs)

  infixl 7 _⋆_ _•_

  _⋆_ : Matrix → Matrix → Matrix
  A ⋆ B = map (λ r → map (dot r) (transpose B)) A

  -- A number times a matrix.
  _•_ : ⟨ R ⟩ → Matrix → Matrix
  c • A = map (map (c ·_)) A

  _^_ : Matrix → ℕ → Matrix
  A ^ zero = identity (length A)
  A ^ suc zero = A
  A ^ suc (suc n) = A ⋆ (A ^ suc n)

  -- The conjugate transpose, for a given conjugation.
  adjoint : (⟨ R ⟩ → ⟨ R ⟩) → Matrix → Matrix
  adjoint bar A = map (map bar) (transpose A)
