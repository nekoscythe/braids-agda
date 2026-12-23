{-
Artin's action of the braid group on the free group.

Put the strands at n+1 punctures of a disk.  The loops x 0, ..., x n around the
punctures generate a free group, and a braid drags the loops along:

    σ i :   x i      ↦  x i · x (i+1) · (x i)⁻¹
            x (i+1)  ↦  x i
            x k      ↦  x k                         for every other k

COUNTING.  n generators, n+1 strands, so BraidGroup n acts on Free (suc n).
ORDER.  g ◂ b is a right action:  g ◂ (b ∙ c) = (g ◂ b) ◂ c.
-}
module Braids.ArtinAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (lCancel)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat hiding (elim ; _·_)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin hiding (elim)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.SymmetricGroup using (SymGroup)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.HITs.FreeGroup using (FreeGroup ; η ; ε ; _·_ ; inv)
  renaming (rec to onLetters ; freeGroupGroup to FreeOn ; freeGroupHom≡ to agree ; trunc to isSetFree)

open import Braids.AdjacentSwaps
open import Braids.BraidGroup
open import Braids.Actions
open import Braids.Permutation
open import Braids.Conjugation

private variable
  n m : ℕ

-- The free group on m letters.
Free : ℕ → Group ℓ-zero
Free m = FreeOn (Fin m)

F : ℕ → Type
F m = FreeGroup (Fin m)

module _ {m : ℕ} where
  open Conj (Free m) public

-- Homomorphisms that agree on the letters agree on every word.
agreeOn : {G : Group ℓ-zero} (φ ψ : GroupHom (Free m) G)
  → (∀ k → fst φ (η k) ≡ fst ψ (η k)) → ∀ g → fst φ g ≡ fst ψ g
agreeOn φ ψ h g = funExt⁻ (cong fst (agree {f = φ} {g = ψ} h)) g

-- Raise every letter by one.
shiftHom : (m : ℕ) → GroupHom (Free m) (Free (suc m))
shiftHom m = onLetters (η ∘ fsuc)

shift : F m → F (suc m)
shift = fst (shiftHom _)

-- ---------------------------------------------------------------------------
-- What a generator does to the letters
-- ---------------------------------------------------------------------------

private
  x₀ : F (suc m)
  x₀ = η fzero
  x₁ : F (suc (suc m))
  x₁ = η (fsuc fzero)

image : (n : ℕ) → Fin n → Fin (suc n) → F (suc n)
image (suc n) fzero fzero = conj x₀ x₁
image (suc n) fzero (fsuc fzero) = x₀
image (suc n) fzero (fsuc (fsuc k)) = η (fsuc (fsuc k))
image (suc n) (fsuc i) fzero = x₀
image (suc n) (fsuc i) (fsuc k) = shift (image n i k)

-- ... and what its inverse does.
image⁻ : (n : ℕ) → Fin n → Fin (suc n) → F (suc n)
image⁻ (suc n) fzero fzero = x₁
image⁻ (suc n) fzero (fsuc fzero) = conj (inv x₁) x₀
image⁻ (suc n) fzero (fsuc (fsuc k)) = η (fsuc (fsuc k))
image⁻ (suc n) (fsuc i) fzero = x₀
image⁻ (suc n) (fsuc i) (fsuc k) = shift (image⁻ n i k)

stepHom step⁻Hom : (n : ℕ) → Fin n → GroupHom (Free (suc n)) (Free (suc n))
stepHom n i = onLetters (image n i)
step⁻Hom n i = onLetters (image⁻ n i)

step step⁻ : (n : ℕ) → Fin n → F (suc n) → F (suc n)
step n i = fst (stepHom n i)
step⁻ n i = fst (step⁻Hom n i)

-- σ (i+1) does to raised words what σ i does to words.
step-shift : (n : ℕ) (i : Fin n) (g : F (suc n)) → step (suc n) (fsuc i) (shift g) ≡ shift (step n i g)
step-shift n i = agreeOn (compGroupHom (shiftHom _) (stepHom _ (fsuc i)))
  (compGroupHom (stepHom n i) (shiftHom _)) λ _ → refl

step⁻-shift : (n : ℕ) (i : Fin n) (g : F (suc n)) → step⁻ (suc n) (fsuc i) (shift g) ≡ shift (step⁻ n i g)
step⁻-shift n i = agreeOn (compGroupHom (shiftHom _) (step⁻Hom _ (fsuc i)))
  (compGroupHom (step⁻Hom n i) (shiftHom _)) λ _ → refl

-- σ 0 does nothing to words that are raised twice.
step-far : (n : ℕ) (g : F n) → step (suc n) fzero (shift (shift g)) ≡ shift (shift g)
step-far n = agreeOn (compGroupHom (compGroupHom (shiftHom _) (shiftHom _)) (stepHom _ fzero))
  (compGroupHom (shiftHom _) (shiftHom _)) λ _ → refl

private
  step⁻step : (n : ℕ) (i : Fin n) (k : Fin (suc n)) → step⁻ n i (image n i k) ≡ η k
  step⁻step (suc n) fzero fzero = conj-conj⁻ x₁ x₀
  step⁻step (suc n) fzero (fsuc fzero) = refl
  step⁻step (suc n) fzero (fsuc (fsuc k)) = refl
  step⁻step (suc n) (fsuc i) fzero = refl
  step⁻step (suc n) (fsuc i) (fsuc k) = step⁻-shift n i (image n i k) ∙ cong shift (step⁻step n i k)

  stepstep⁻ : (n : ℕ) (i : Fin n) (k : Fin (suc n)) → step n i (image⁻ n i k) ≡ η k
  stepstep⁻ (suc n) fzero fzero = refl
  stepstep⁻ (suc n) fzero (fsuc fzero) = conj⁻-conj x₀ x₁
  stepstep⁻ (suc n) fzero (fsuc (fsuc k)) = refl
  stepstep⁻ (suc n) (fsuc i) fzero = refl
  stepstep⁻ (suc n) (fsuc i) (fsuc k) = step-shift n i (image⁻ n i k) ∙ cong shift (stepstep⁻ n i k)

stepEquiv : (n : ℕ) → Fin n → F (suc n) ≃ F (suc n)
stepEquiv n i = isoToEquiv (iso (step n i) (step⁻ n i)
  (agreeOn (compGroupHom (step⁻Hom n i) (stepHom n i)) idGroupHom (stepstep⁻ n i))
  (agreeOn (compGroupHom (stepHom n i) (step⁻Hom n i)) idGroupHom (step⁻step n i)))

-- ---------------------------------------------------------------------------
-- The braid relations hold on the letters
-- ---------------------------------------------------------------------------

private
  commuteOn : (n : ℕ) (i j : Fin n) → Far i j → (k : Fin (suc n))
    → step n j (image n i k) ≡ step n i (image n j k)
  commuteOn (suc n) (fsuc i) (fsuc j) f fzero = refl
  commuteOn (suc n) (fsuc i) (fsuc j) f (fsuc k) =
    step-shift n j (image n i k) ∙ cong shift (commuteOn n i j f k) ∙ sym (step-shift n i (image n j k))
  commuteOn (suc (suc n)) fzero (fsuc (fsuc j)) f fzero = refl
  commuteOn (suc (suc n)) fzero (fsuc (fsuc j)) f (fsuc fzero) = refl
  commuteOn (suc (suc n)) fzero (fsuc (fsuc j)) f (fsuc (fsuc k)) = sym (step-far (suc n) (image n j k))

  -- Only x₀ needs work:   both sides send it to  x₀ x₁ x₂ x₁⁻¹ x₀⁻¹.
  braidOn : (n : ℕ) (i j : Fin n) → Adj i j → (k : Fin (suc n))
    → step n i (step n j (image n i k)) ≡ step n j (step n i (image n j k))
  braidOn (suc n) (fsuc i) (fsuc j) a fzero = refl
  braidOn (suc n) (fsuc i) (fsuc j) a (fsuc k) =
    twice i j (image n i k) ∙ cong shift (braidOn n i j a k) ∙ sym (twice j i (image n j k))
    where
    twice : (i j : Fin n) (g : F (suc n))
      → step (suc n) (fsuc i) (step (suc n) (fsuc j) (shift g)) ≡ shift (step n i (step n j g))
    twice i j g = cong (step (suc n) (fsuc i)) (step-shift n j g) ∙ step-shift n i (step n j g)
  braidOn (suc (suc n)) fzero (fsuc fzero) a fzero = sym (conj-conj x₀ x₁ (η (fsuc (fsuc fzero))))
  braidOn (suc (suc n)) fzero (fsuc fzero) a (fsuc fzero) = refl
  braidOn (suc (suc n)) fzero (fsuc fzero) a (fsuc (fsuc fzero)) = refl
  braidOn (suc (suc n)) fzero (fsuc fzero) a (fsuc (fsuc (fsuc k))) = refl

  step-commute : (n : ℕ) (i j : Fin n) → Far i j → ∀ g → step n j (step n i g) ≡ step n i (step n j g)
  step-commute n i j f = agreeOn (compGroupHom (stepHom n i) (stepHom n j))
    (compGroupHom (stepHom n j) (stepHom n i)) (commuteOn n i j f)

  step-braid : (n : ℕ) (i j : Fin n) → Adj i j
    → ∀ g → step n i (step n j (step n i g)) ≡ step n j (step n i (step n j g))
  step-braid n i j a = agreeOn
    (compGroupHom (stepHom n i) (compGroupHom (stepHom n j) (stepHom n i)))
    (compGroupHom (stepHom n j) (compGroupHom (stepHom n i) (stepHom n j))) (braidOn n i j a)

-- ---------------------------------------------------------------------------
-- The action of a braid
-- ---------------------------------------------------------------------------

private
  onSet : (n : ℕ) → GroupHom (BraidGroup n) (SymGroup (F (suc n)) isSetFree)
  onSet n = braidAction (F (suc n) , isSetFree) (stepEquiv n) (step-commute n) (step-braid n)

infixl 25 _◂_

-- The definition is hidden (opaque): from here on, only the three laws are used.
opaque
  _◂_ : F (suc n) → B n → F (suc n)
  g ◂ b = equivFun (fst (onSet _) b) g

  ◂-1 : (g : F (suc n)) → g ◂ refl ≡ g
  ◂-1 = transportRefl

  ◂-∙ : (g : F (suc n)) (b c : B n) → g ◂ (b ∙ c) ≡ g ◂ b ◂ c
  ◂-∙ {n} g b c = cong (λ e → equivFun e g) (IsGroupHom.pres· (snd (onSet n)) b c)

  ◂-σ : (g : F (suc n)) (i : Fin n) → g ◂ σ i ≡ step n i g
  ◂-σ {n} g i = cong (λ e → equivFun e g)
    (braidAction-σ (F (suc n) , isSetFree) (stepEquiv n) (step-commute n) (step-braid n) i)

◂-sym : (g : F (suc n)) (b : B n) → g ◂ b ◂ sym b ≡ g
◂-sym g b = sym (◂-∙ g b (sym b)) ∙ cong (g ◂_) (GroupStr.·InvR (snd (BraidGroup _)) b) ∙ ◂-1 g

sym-◂ : (g : F (suc n)) (b : B n) → g ◂ sym b ◂ b ≡ g
sym-◂ g b = ◂-sym g (sym b)

◂-σ⁻ : (g : F (suc n)) (i : Fin n) → g ◂ sym (σ i) ≡ step⁻ n i g
◂-σ⁻ {n} g i = cong (_◂ sym (σ i)) (sym (secEq (stepEquiv n i) g) ∙ sym (◂-σ (step⁻ n i g) i))
  ∙ ◂-sym (step⁻ n i g) (σ i)

-- Every braid acts by a homomorphism.
◂-hom : (b : B n) → IsGroupHom (snd (Free (suc n))) (_◂ b) (snd (Free (suc n)))
◂-hom {n} = subgroupInduction _ (λ b → isPropIsGroupHom _ _)
  (makeIsGroupHom λ g h → ◂-1 (g · h) ∙ sym (cong₂ _·_ (◂-1 g) (◂-1 h)))
  (λ i → makeIsGroupHom λ g h → ◂-σ (g · h) i ∙ sym (cong₂ _·_ (◂-σ g i) (◂-σ h i)))
  (λ b c p q → makeIsGroupHom λ g h →
    ◂-∙ (g · h) b c
    ∙ cong (_◂ c) (IsGroupHom.pres· p g h)
    ∙ IsGroupHom.pres· q (g ◂ b) (h ◂ b)
    ∙ sym (cong₂ _·_ (◂-∙ g b c) (◂-∙ h b c)))
  (λ b p → makeIsGroupHom λ g h → let b⁻ = sym b in
    cong (_◂ b⁻) (sym (IsGroupHom.pres· p (g ◂ b⁻) (h ◂ b⁻) ∙ cong₂ _·_ (sym-◂ g b) (sym-◂ h b)))
    ∙ ◂-sym ((g ◂ b⁻) · (h ◂ b⁻)) b)

◂Hom : B n → GroupHom (Free (suc n)) (Free (suc n))
◂Hom b = (_◂ b) , ◂-hom b

◂-· : (b : B n) (g h : F (suc n)) → (g · h) ◂ b ≡ (g ◂ b) · (h ◂ b)
◂-· b = IsGroupHom.pres· (◂-hom b)

◂-conj : (b : B n) (g h : F (suc n)) → conj g h ◂ b ≡ conj (g ◂ b) (h ◂ b)
◂-conj b g h = ◂-· b (g · h) (inv g) ∙ cong₂ _·_ (◂-· b g h) (IsGroupHom.presinv (◂-hom b) g)

-- ---------------------------------------------------------------------------
-- The action and the permutation of a braid
-- ---------------------------------------------------------------------------

private
  image-conj : (n : ℕ) (i : Fin n) (k : Fin (suc n))
    → Σ[ w ∈ F (suc n) ] image n i k ≡ conj w (η (swapFun i k))
  image-conj (suc n) fzero fzero = x₀ , refl
  image-conj (suc n) fzero (fsuc fzero) = ε , sym (1-conj _)
  image-conj (suc n) fzero (fsuc (fsuc k)) = ε , sym (1-conj _)
  image-conj (suc n) (fsuc i) fzero = ε , sym (1-conj _)
  image-conj (suc n) (fsuc i) (fsuc k) = let (w , p) = image-conj n i k in shift w , cong shift p

-- A braid sends the letter k to a conjugate of the letter at the place where
-- strand k ends.
letter-moves : (b : B n) (k : Fin (suc n))
  → ∥ Σ[ w ∈ F (suc n) ] η k ◂ b ≡ conj w (η (equivFun (permOf b) k)) ∥₁
letter-moves {n} = subgroupInduction _ (λ _ → isPropΠ λ _ → squash₁)
  (λ k → ∣ ε , ◂-1 (η k) ∙ sym (1-conj _)
    ∙ cong (λ j → conj ε (η j)) (sym (transportRefl k)) ∣₁)
  (λ i k → let (w , p) = image-conj n i k in
    ∣ w , ◂-σ (η k) i ∙ p ∙ cong (λ e → conj w (η (equivFun e k))) (sym (permOf-σ i)) ∣₁)
  (λ b c p q k → PT.rec squash₁ (λ (w , p') → PT.map (λ (v , q') → (w ◂ c) · v ,
      (◂-∙ (η k) b c ∙ cong (_◂ c) p' ∙ ◂-conj c w (η (equivFun (permOf b) k))
        ∙ cong (conj (w ◂ c)) q' ∙ sym (·-conj (w ◂ c) v (η (equivFun (permOf c) (equivFun (permOf b) k))))
        ∙ cong (λ e → conj ((w ◂ c) · v) (η (equivFun e k))) (sym (permOf-∙ b c))))
    (q (equivFun (permOf b) k))) (p k))
  (λ b p k → let j = equivFun (permOf (sym b)) k
                 back : equivFun (permOf b) j ≡ k
                 back = cong (λ e → equivFun e k) (sym (permOf-∙ (sym b) b) ∙ cong permOf (lCancel b))
                   ∙ transportRefl k in
    PT.map (λ (w , p') → inv (w ◂ sym b) ,
      sym (conj⁻ (sym (◂-conj (sym b) w (η k)) ∙ cong (λ i → conj w (η i) ◂ sym b) (sym back)
        ∙ cong (_◂ sym b) (sym p') ∙ ◂-sym (η j) b))) (p j))

-- ---------------------------------------------------------------------------
-- Artin's homomorphism  B → Aut F
-- ---------------------------------------------------------------------------

-- The automorphisms of a group.  The product does the left factor first.
AutGroup : Group ℓ-zero → Group ℓ-zero
AutGroup G = makeGroup {G = GroupEquiv G G} idGroupEquiv compGroupEquiv invGroupEquiv
  (isSetΣSndProp (isOfHLevel≃ 2 is-set is-set) λ _ → isPropIsGroupHom G G)
  (λ _ _ _ → ext λ _ → refl) (λ _ → ext λ _ → refl) (λ _ → ext λ _ → refl)
  (λ e → ext (retEq (fst e))) (λ e → ext (secEq (fst e)))
  where
  open GroupStr (snd G)
  ext : {e f : GroupEquiv G G} → (∀ x → equivFun (fst e) x ≡ equivFun (fst f) x) → e ≡ f
  ext h = GroupEquiv≡ (equivEq (funExt h))

artin : (n : ℕ) → GroupHom (BraidGroup n) (AutGroup (Free (suc n)))
artin n = (λ b → isoToEquiv (iso (_◂ b) (_◂ sym b) (λ g → sym-◂ g b) (λ g → ◂-sym g b)) , ◂-hom b)
  , makeIsGroupHom λ b c → GroupEquiv≡ (equivEq (funExt λ g → ◂-∙ g b c))
