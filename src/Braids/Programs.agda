{-
Braid programs: words that can be run.

A program is a list of letters.  The letter  over i  crosses strands i and i+1,
and  under i  undoes this.  Every program has a braid as its meaning, and every
braid is the meaning of some program.

A program runs on any set with an action of the braid group, one letter at a time.
run-correct says that this is the same as carrying the point along the braid:

                  run w
             X — — — — — > X
             ^             ^
          id |             | id
             |             |
             X — — — — — > X
              carry along
                 ⟦ w ⟧

So two programs with the same braid do the same (same-braid).  Running a program
is an ordinary recursion on a list, which Agda does much faster than transport.
-}
module Braids.Programs where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.List hiding ([_])
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)

open import Braids.AdjacentSwaps
open import Braids.BraidGroup
open import Braids.Actions

private variable
  n : ℕ

data Letter (n : ℕ) : Type where
  over under : Fin n → Letter n

Program : ℕ → Type
Program n = List (Letter n)

-- ---------------------------------------------------------------------------
-- The braid of a program
-- ---------------------------------------------------------------------------

letter : Letter n → B n
letter (over i) = σ i
letter (under i) = sym (σ i)

⟦_⟧ : Program n → B n
⟦ [] ⟧ = refl
⟦ l ∷ w ⟧ = letter l ∙ ⟦ w ⟧

⟦⟧-++ : (v w : Program n) → ⟦ v ++ w ⟧ ≡ ⟦ v ⟧ ∙ ⟦ w ⟧
⟦⟧-++ [] w = lUnit _
⟦⟧-++ (l ∷ v) w = cong (letter l ∙_) (⟦⟧-++ v w) ∙ assoc _ _ _

flip : Letter n → Letter n
flip (over i) = under i
flip (under i) = over i

-- The program that undoes a program: flip each letter and read backwards.
undo : Program n → Program n
undo [] = []
undo (l ∷ w) = undo w ++ (flip l ∷ [])

⟦⟧-undo : (w : Program n) → ⟦ undo w ⟧ ≡ sym ⟦ w ⟧
⟦⟧-undo [] = refl
⟦⟧-undo (l ∷ w) = ⟦⟧-++ (undo w) _
  ∙ cong₂ _∙_ (⟦⟧-undo w) (sym (rUnit _) ∙ letter-flip l)
  ∙ sym (symDistr (letter l) ⟦ w ⟧)
  where
  letter-flip : (l : Letter n) → letter (flip l) ≡ sym (letter l)
  letter-flip (over i) = refl
  letter-flip (under i) = refl

-- Every braid is the braid of a program.
program : (b : B n) → ∥ Σ[ w ∈ Program n ] ⟦ w ⟧ ≡ b ∥₁
program = subgroupInduction _ (λ _ → squash₁)
  ∣ [] , refl ∣₁
  (λ i → ∣ over i ∷ [] , sym (rUnit _) ∣₁)
  (λ b c → PT.map2 λ (v , p) (w , q) → v ++ w , ⟦⟧-++ v w ∙ cong₂ _∙_ p q)
  (λ b → PT.map λ (w , p) → undo w , ⟦⟧-undo w ∙ cong sym p)

-- ---------------------------------------------------------------------------
-- Running a program
-- ---------------------------------------------------------------------------

module Run {n : ℕ} (X : hSet ℓ-zero) (e : Fin n → ⟨ X ⟩ ≃ ⟨ X ⟩)
  (e-commute : ∀ i j → Far i j → ∀ x →
    equivFun (e j) (equivFun (e i) x) ≡ equivFun (e i) (equivFun (e j) x))
  (e-braid : ∀ i j → Adj i j → ∀ x →
    equivFun (e i) (equivFun (e j) (equivFun (e i) x)) ≡ equivFun (e j) (equivFun (e i) (equivFun (e j) x)))
  where

  private
    act = braidAction X e e-commute e-braid
    act-σ = braidAction-σ X e e-commute e-braid

  -- Carry x along the braid b.  The definition is hidden, because transport gets
  -- several times slower with each letter of b.  The laws are enough to use it.
  opaque
    carry : ⟨ X ⟩ → B n → ⟨ X ⟩
    carry x b = equivFun (fst act b) x

    carry-1 : ∀ x → carry x refl ≡ x
    carry-1 x = cong (λ f → equivFun f x) (IsGroupHom.pres1 (snd act))

    carry-∙ : ∀ x b c → carry x (b ∙ c) ≡ carry (carry x b) c
    carry-∙ x b c = cong (λ f → equivFun f x) (IsGroupHom.pres· (snd act) b c)

    carry-σ : ∀ x i → carry x (σ i) ≡ equivFun (e i) x
    carry-σ x i = cong (λ f → equivFun f x) (act-σ i)

    carry-σ⁻ : ∀ x i → carry x (sym (σ i)) ≡ invEq (e i) x
    carry-σ⁻ x i = cong (λ f → equivFun f x)
      (IsGroupHom.presinv (snd act) (σ i) ∙ cong invEquiv (act-σ i))

  step : ⟨ X ⟩ → Letter n → ⟨ X ⟩
  step x (over i) = equivFun (e i) x
  step x (under i) = invEq (e i) x

  run : ⟨ X ⟩ → Program n → ⟨ X ⟩
  run x [] = x
  run x (l ∷ w) = run (step x l) w

  private
    step-correct : ∀ x l → step x l ≡ carry x (letter l)
    step-correct x (over i) = sym (carry-σ x i)
    step-correct x (under i) = sym (carry-σ⁻ x i)

  run-correct : ∀ x w → run x w ≡ carry x ⟦ w ⟧
  run-correct x [] = sym (carry-1 x)
  run-correct x (l ∷ w) = run-correct (step x l) w
    ∙ cong (λ y → carry y ⟦ w ⟧) (step-correct x l) ∙ sym (carry-∙ x (letter l) ⟦ w ⟧)

  same-braid : ∀ v w → ⟦ v ⟧ ≡ ⟦ w ⟧ → ∀ x → run x v ≡ run x w
  same-braid v w p x = run-correct x v ∙ cong (carry x) p ∙ sym (run-correct x w)
