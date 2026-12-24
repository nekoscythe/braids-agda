{-
Examples of combing, computed by Agda.

Every test below is checked by evaluation: its proof is refl.  To try your own,
evaluate an expression in this module, for example from the shell:

    bin/agda-eval src/Braids/CombExamples.agda "show (combW (twist 3))"

show (combW w) prints three things:

    the word strand 0 runs along       x j is a loop around strand j+1
    the program of the other strands   over i crosses strands i and i+1 of those
    the place where strand 0 ends      0 for a pure braid
-}
module Braids.CombExamples where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.List using (List ; [] ; _∷_ ; _++_)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin ; fzero ; fsuc)

open import Braids.Programs
open import Braids.PureBraidGroup using (P)
open import Braids.Splitting using (drop ; toBraid)
open import Braids.Words
open import Braids.CombWords
open import Braids.Fibonacci using (NOT ; NOT-pure ; same-by-running ; matrix)

-- ---------------------------------------------------------------------------
-- Some programs
-- ---------------------------------------------------------------------------

rep : {A : Type} → ℕ → List A → List A
rep zero w = []
rep (suc k) w = w ++ rep k w

-- σ 0 σ 1 ⋯ σ (n-1)
row : (n : ℕ) → Program n
row zero = []
row (suc n) = over fzero ∷ raiseP (row n)

-- The full twist on n+1 strands: all strands turn once around together.
twist : (n : ℕ) → Program n
twist n = rep (suc n) (row n)

σ₀ σ₁ σ₀⁻¹ σ₁⁻¹ : Letter 2
σ₀ = over fzero
σ₁ = over (fsuc fzero)
σ₀⁻¹ = under fzero
σ₁⁻¹ = under (fsuc fzero)

-- ---------------------------------------------------------------------------
-- 1. The full twist: strand 0 goes once around all the others, and the others do
--    a full twist of their own.
-- ---------------------------------------------------------------------------

_ : show (combW (twist 2)) ≡ (x 0 ∷ x 1 ∷ [] , over 0 ∷ over 0 ∷ [] , 0)
_ = refl

_ : show (combW (twist 3)) ≡ (x 0 ∷ x 1 ∷ x 2 ∷ [] , showP (twist 2) , 0)
_ = refl

_ : show (combW (twist 5)) ≡ (x 0 ∷ x 1 ∷ x 2 ∷ x 3 ∷ x 4 ∷ [] , showP (twist 4) , 0)
_ = refl

-- The remaining program is exactly the smaller full twist.
_ : others (combW (twist 6)) ≡ twist 5
_ = refl

-- ---------------------------------------------------------------------------
-- 2. The pieces depend only on the braid, not on the program.
-- ---------------------------------------------------------------------------

-- σ₀ σ₁ σ₀ and σ₁ σ₀ σ₁ are the same braid, written two ways.
_ : show (combW (σ₀ ∷ σ₁ ∷ σ₀ ∷ [])) ≡ (x 0 ∷ x 1 ∷ [] , over 0 ∷ [] , 2)
_ = refl

_ : show (combW (σ₁ ∷ σ₀ ∷ σ₁ ∷ [])) ≡ (x 0 ∷ x 1 ∷ [] , over 0 ∷ [] , 2)
_ = refl

-- σ₁ σ₀² σ₁⁻¹ and σ₀⁻¹ σ₁² σ₀ are both strand 0 going once around strand 2.
_ : show (combW (σ₁ ∷ σ₀ ∷ σ₀ ∷ σ₁⁻¹ ∷ [])) ≡ (x 1 ∷ [] , [] , 0)
_ = refl

_ : show (combW (σ₀⁻¹ ∷ σ₁ ∷ σ₁ ∷ σ₀ ∷ [])) ≡ (x 1 ∷ [] , [] , 0)
_ = refl

-- A braid followed by its undoing is nothing.
_ : show (combW (twist 3 ++ undo (twist 3))) ≡ ([] , [] , 0)
_ = refl

-- ---------------------------------------------------------------------------
-- 3. Braids that are not pure: strand 0 ends somewhere else.
-- ---------------------------------------------------------------------------

-- σ₀ is strand 0 going once around strand 1 (σ₀²), then back by σ₀⁻¹.
_ : show (combW (σ₀ ∷ [])) ≡ (x 0 ∷ [] , [] , 1)
_ = refl

-- σ₀ σ₁ σ₂ σ₃ takes strand 0 to the far end: around all the others, then back.
_ : show (combW (row 4)) ≡ (x 0 ∷ x 1 ∷ x 2 ∷ x 3 ∷ [] , [] , 4)
_ = refl

-- ---------------------------------------------------------------------------
-- 4. The NOT gate of the Fibonacci qubit
-- ---------------------------------------------------------------------------

-- NOT = σ₁² σ₀⁻⁴ σ₁² σ₀⁻⁴ σ₁² σ₀⁻⁴ σ₁².  Strand 0 runs along a word of 16 letters,
-- and the other two strands cross 8 times.
NOT-loop : List Gen
NOT-loop = x⁻¹ 1 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷ x⁻¹ 1 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷
           x⁻¹ 1 ∷ x⁻¹ 0 ∷ x⁻¹ 0 ∷ x 1 ∷ x 0 ∷ x 1 ∷ x 0 ∷ x 1 ∷ []

_ : show (combW NOT) ≡ (NOT-loop , rep 8 (over 0 ∷ []) , 0)
_ = refl

-- Forgetting strand 0 of the pure braid NOT leaves σ₀⁸ on the other two strands.
NOT-others : others (combW NOT) ≡ rep 8 (over fzero ∷ [])
NOT-others = refl

drop-NOT : toBraid (fst (drop 1) NOT-pure) ≡ ⟦ rep 8 (over fzero ∷ []) ⟧
drop-NOT = dropW-ok NOT-pure NOT refl ∙ cong ⟦_⟧ NOT-others

-- Putting the pieces back together gives the same gate, checked by running both.
NOT-recombed : matrix ⟦ uncomb (combW NOT) ⟧ ≡ matrix ⟦ NOT ⟧
NOT-recombed = same-by-running (uncomb (combW NOT)) NOT refl

-- ---------------------------------------------------------------------------
-- 5. Speed: the full twist 60 times on 5 strands, a program of 1,200 letters
-- ---------------------------------------------------------------------------

-- The full twist commutes with everything, so its pieces just repeat.
_ : loop (combW (rep 60 (twist 4))) ≡ rep 60 (loop (combW (twist 4)))
_ = refl

_ : others (combW (rep 60 (twist 4))) ≡ rep 60 (twist 3)
_ = refl
