{-
Words in the free group as lists that Agda can compute with.

A word is a list of letters x j and inverse letters x j⁻¹.  Putting two words
together cancels x j x j⁻¹ where they meet, so words built here stay reduced.
⟪ w ⟫ is the element of the free group, and every operation comes with a proof
that it does the right thing to ⟪ w ⟫.

    v ⊙ w        the product
    invW w       the inverse
    act p w      Artin's action of the braid of the program p
-}
module Braids.Words where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool ; true ; false ; not ; false≢true)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List ; [] ; _∷_)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin ; fzero ; fsuc ; toℕ)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.HITs.FreeGroup using (η ; ε ; _·_ ; inv) renaming (rec to onLetters)

open import Braids.BraidGroup
open import Braids.ArtinAction
open import Braids.Programs using (Letter ; over ; under ; Program ; ⟦_⟧ ; letter)

private variable
  n m k : ℕ

private
  module FG {m : ℕ} = GroupStr (snd (Free m))
  module GT {m : ℕ} = GroupTheory (Free m)

-- A letter (true , j) is x j, and (false , j) is its inverse.
Sign : ℕ → Type
Sign m = Bool × Fin m

Word : ℕ → Type
Word m = List (Sign m)

letterOf : Sign m → F m
letterOf (true , j) = η j
letterOf (false , j) = inv (η j)

⟪_⟫ : Word m → F m
⟪ [] ⟫ = ε
⟪ a ∷ w ⟫ = letterOf a · ⟪ w ⟫

-- ---------------------------------------------------------------------------
-- Products with cancellation
-- ---------------------------------------------------------------------------

_=ᶠ_ : Fin m → Fin m → Bool
_=ᶠ_ {suc m} fzero fzero = true
_=ᶠ_ {suc m} (fsuc i) (fsuc j) = i =ᶠ j
_=ᶠ_ {suc m} fzero (fsuc j) = false
_=ᶠ_ {suc m} (fsuc i) fzero = false

=ᶠ-true : (i j : Fin m) → i =ᶠ j ≡ true → i ≡ j
=ᶠ-true {suc m} fzero fzero _ = refl
=ᶠ-true {suc m} (fsuc i) (fsuc j) p = cong fsuc (=ᶠ-true i j p)
=ᶠ-true {suc m} fzero (fsuc j) p = ⊥.rec (false≢true p)
=ᶠ-true {suc m} (fsuc i) fzero p = ⊥.rec (false≢true p)

-- Do a and b cancel?
cancels : Sign m → Sign m → Bool
cancels (true , i) (false , j) = i =ᶠ j
cancels (false , i) (true , j) = i =ᶠ j
cancels (true , i) (true , j) = false
cancels (false , i) (false , j) = false

cancels-ok : (a b : Sign m) → cancels a b ≡ true → letterOf a · letterOf b ≡ ε
cancels-ok (true , i) (false , j) p = cong (λ j → η i · inv (η j)) (sym (=ᶠ-true i j p)) ∙ FG.·InvR (η i)
cancels-ok (false , i) (true , j) p = cong (λ j → inv (η i) · η j) (sym (=ᶠ-true i j p)) ∙ FG.·InvL (η i)
cancels-ok (true , i) (true , j) p = ⊥.rec (false≢true p)
cancels-ok (false , i) (false , j) p = ⊥.rec (false≢true p)

private
  pick : Bool → Sign m → Sign m → Word m → Word m
  pick true a b w = w
  pick false a b w = a ∷ b ∷ w

  pick-ok : (c : Bool) (a b : Sign m) (w : Word m) → (c ≡ true → letterOf a · letterOf b ≡ ε)
    → ⟪ pick c a b w ⟫ ≡ letterOf a · (letterOf b · ⟪ w ⟫)
  pick-ok true a b w h = sym (FG.·IdL _) ∙ cong (_· ⟪ w ⟫) (sym (h refl)) ∙ sym (FG.·Assoc _ _ _)
  pick-ok false a b w h = refl

-- Put a in front of w, cancelling if it can.
cons : Sign m → Word m → Word m
cons a [] = a ∷ []
cons a (b ∷ w) = pick (cancels a b) a b w

cons-ok : (a : Sign m) (w : Word m) → ⟪ cons a w ⟫ ≡ letterOf a · ⟪ w ⟫
cons-ok a [] = refl
cons-ok a (b ∷ w) = pick-ok (cancels a b) a b w (cancels-ok a b)

infixr 5 _⊙_

_⊙_ : Word m → Word m → Word m
[] ⊙ w = w
(a ∷ v) ⊙ w = cons a (v ⊙ w)

⊙-ok : (v w : Word m) → ⟪ v ⊙ w ⟫ ≡ ⟪ v ⟫ · ⟪ w ⟫
⊙-ok [] w = sym (FG.·IdL _)
⊙-ok (a ∷ v) w = cons-ok a (v ⊙ w) ∙ cong (letterOf a ·_) (⊙-ok v w) ∙ FG.·Assoc _ _ _

-- ---------------------------------------------------------------------------
-- Inverses, raising, substituting
-- ---------------------------------------------------------------------------

flipS : Sign m → Sign m
flipS (s , j) = not s , j

letterOf-flip : (a : Sign m) → letterOf (flipS a) ≡ inv (letterOf a)
letterOf-flip (true , j) = refl
letterOf-flip (false , j) = sym (GT.invInv (η j))

invW : Word m → Word m
invW [] = []
invW (a ∷ w) = invW w ⊙ (flipS a ∷ [])

invW-ok : (w : Word m) → ⟪ invW w ⟫ ≡ inv ⟪ w ⟫
invW-ok [] = sym GT.inv1g
invW-ok (a ∷ w) = ⊙-ok (invW w) _ ∙ cong₂ _·_ (invW-ok w) (FG.·IdR _ ∙ letterOf-flip a)
  ∙ sym (GT.invDistr (letterOf a) ⟪ w ⟫)

-- Raise every letter by one.
shiftW : Word m → Word (suc m)
shiftW [] = []
shiftW ((s , j) ∷ w) = (s , fsuc j) ∷ shiftW w

shiftW-ok : (w : Word m) → ⟪ shiftW w ⟫ ≡ shift ⟪ w ⟫
shiftW-ok [] = refl
shiftW-ok ((true , j) ∷ w) = cong (η (fsuc j) ·_) (shiftW-ok w)
shiftW-ok ((false , j) ∷ w) = cong (inv (η (fsuc j)) ·_) (shiftW-ok w)

-- Replace each letter x j by the word s j.
substW : (Fin m → Word k) → Word m → Word k
substW s [] = []
substW s ((true , j) ∷ w) = s j ⊙ substW s w
substW s ((false , j) ∷ w) = invW (s j) ⊙ substW s w

substW-ok : (s : Fin m → Word k) (w : Word m)
  → ⟪ substW s w ⟫ ≡ fst (onLetters {Group = Free k} (λ j → ⟪ s j ⟫)) ⟪ w ⟫
substW-ok s [] = refl
substW-ok s ((true , j) ∷ w) = ⊙-ok (s j) _ ∙ cong (⟪ s j ⟫ ·_) (substW-ok s w)
substW-ok s ((false , j) ∷ w) = ⊙-ok (invW (s j)) _ ∙ cong₂ _·_ (invW-ok (s j)) (substW-ok s w)

-- ---------------------------------------------------------------------------
-- Artin's action on words
-- ---------------------------------------------------------------------------

private
  x₀ : Sign (suc m)
  x₀ = true , fzero
  x₁ : Sign (suc (suc m))
  x₁ = true , fsuc fzero

-- What σ i and its inverse do to the letter x k, as in Braids.ArtinAction.
imageW imageW⁻ : (n : ℕ) → Fin n → Fin (suc n) → Word (suc n)
imageW (suc n) fzero fzero = x₀ ∷ x₁ ∷ flipS x₀ ∷ []
imageW (suc n) fzero (fsuc fzero) = x₀ ∷ []
imageW (suc n) fzero (fsuc (fsuc k)) = (true , fsuc (fsuc k)) ∷ []
imageW (suc n) (fsuc i) fzero = x₀ ∷ []
imageW (suc n) (fsuc i) (fsuc k) = shiftW (imageW n i k)

imageW⁻ (suc n) fzero fzero = x₁ ∷ []
imageW⁻ (suc n) fzero (fsuc fzero) = flipS x₁ ∷ x₀ ∷ x₁ ∷ []
imageW⁻ (suc n) fzero (fsuc (fsuc k)) = (true , fsuc (fsuc k)) ∷ []
imageW⁻ (suc n) (fsuc i) fzero = x₀ ∷ []
imageW⁻ (suc n) (fsuc i) (fsuc k) = shiftW (imageW⁻ n i k)

private
  one : (a : F m) → a · ε ≡ a
  one = FG.·IdR

imageW-ok : (n : ℕ) (i : Fin n) (k : Fin (suc n)) → ⟪ imageW n i k ⟫ ≡ image n i k
imageW-ok (suc n) fzero fzero = cong (λ z → η fzero · (η (fsuc fzero) · z)) (one _) ∙ FG.·Assoc _ _ _
imageW-ok (suc n) fzero (fsuc fzero) = one _
imageW-ok (suc n) fzero (fsuc (fsuc k)) = one _
imageW-ok (suc n) (fsuc i) fzero = one _
imageW-ok (suc n) (fsuc i) (fsuc k) = shiftW-ok (imageW n i k) ∙ cong shift (imageW-ok n i k)

imageW⁻-ok : (n : ℕ) (i : Fin n) (k : Fin (suc n)) → ⟪ imageW⁻ n i k ⟫ ≡ image⁻ n i k
imageW⁻-ok (suc n) fzero fzero = one _
imageW⁻-ok (suc n) fzero (fsuc fzero) =
  cong (λ z → inv (η (fsuc fzero)) · (η fzero · z)) (one _ ∙ sym (GT.invInv _)) ∙ FG.·Assoc _ _ _
imageW⁻-ok (suc n) fzero (fsuc (fsuc k)) = one _
imageW⁻-ok (suc n) (fsuc i) fzero = one _
imageW⁻-ok (suc n) (fsuc i) (fsuc k) = shiftW-ok (imageW⁻ n i k) ∙ cong shift (imageW⁻-ok n i k)

actLetter : Letter n → Word (suc n) → Word (suc n)
actLetter (over i) = substW (imageW _ i)
actLetter (under i) = substW (imageW⁻ _ i)

actLetter-ok : (l : Letter n) (w : Word (suc n)) → ⟪ actLetter l w ⟫ ≡ ⟪ w ⟫ ◂ letter l
actLetter-ok {n} (over i) w = substW-ok _ w
  ∙ agreeOn (onLetters (λ j → ⟪ imageW n i j ⟫)) (stepHom n i) (imageW-ok n i) ⟪ w ⟫
  ∙ sym (◂-σ ⟪ w ⟫ i)
actLetter-ok {n} (under i) w = substW-ok _ w
  ∙ agreeOn (onLetters (λ j → ⟪ imageW⁻ n i j ⟫)) (step⁻Hom n i) (imageW⁻-ok n i) ⟪ w ⟫
  ∙ sym (◂-σ⁻ ⟪ w ⟫ i)

-- What the braid of the program p does to the word w.
act : Program n → Word (suc n) → Word (suc n)
act [] w = w
act (l ∷ p) w = act p (actLetter l w)

act-ok : (p : Program n) (w : Word (suc n)) → ⟪ act p w ⟫ ≡ ⟪ w ⟫ ◂ ⟦ p ⟧
act-ok [] w = sym (◂-1 ⟪ w ⟫)
act-ok (l ∷ p) w = act-ok p (actLetter l w) ∙ cong (_◂ ⟦ p ⟧) (actLetter-ok l w)
  ∙ sym (◂-∙ ⟪ w ⟫ (letter l) ⟦ p ⟧)

-- ---------------------------------------------------------------------------
-- Printing
-- ---------------------------------------------------------------------------

-- Agda prints these with numbers in place of Fin.
data Gen : Type where
  x x⁻¹ : ℕ → Gen

showW : Word m → List Gen
showW [] = []
showW ((true , j) ∷ w) = x (toℕ j) ∷ showW w
showW ((false , j) ∷ w) = x⁻¹ (toℕ j) ∷ showW w
