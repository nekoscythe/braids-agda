{-
Artin's theorem: the action of the braid group on the free group is faithful.

    If a braid b fixes every word, then b = 1.

PROOF, by induction on the number of strands.  Comb the braid:

    b  =  push f ∙ add b' ∙ slide k                        (Braids.Combing)

and watch what b does to the letters.

  1. b sends x 0 to a conjugate of x k.  As b fixes x 0, we get k = 0.
  2. Forget strand 0.  Then push f does nothing and b' is left, so b' fixes every
     word.  By induction b' = 1.
  3. Now b = push f, and it sends x 0 to w · x 0 · w⁻¹, where w becomes f when
     strand 0 is forgotten.  As b fixes x 0, the word w commutes with x 0.  Such a
     word becomes trivial when x 0 is forgotten, so f = 1.  Hence b = 1.

COUNTING.  n generators, n+1 strands, so B n acts on words in n+1 letters.
-}
module Braids.ArtinFaithful where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Data.Bool using (Bool ; true ; false ; not ; notnot ; not≢const ; isSetBool)
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Int using (pos ; injPos)
open import Cubical.Data.Nat hiding (elim ; _·_)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin hiding (elim)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.SymmetricGroup using (SymGroup)
open import Cubical.HITs.FreeGroup using (FreeGroup ; η ; ε ; _·_ ; inv ; winding)
  renaming (rec to onLetters ; trunc to isSetFree ; elimProp to elimWord)
open import Cubical.HITs.FreeGroup.NormalForm using (discreteFreeGroup)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.Relation.Nullary

open import Braids.AdjacentSwaps
open import Braids.BraidGroup
open import Braids.Actions
open import Braids.Conjugation
open import Braids.ArtinAction
open import Braids.Combing

private variable
  n m : ℕ

x₀ : F (suc m)
x₀ = η fzero

-- ---------------------------------------------------------------------------
-- Forgetting strand 0
-- ---------------------------------------------------------------------------

forgetLetter : (m : ℕ) → Fin (suc m) → F m
forgetLetter m fzero = ε
forgetLetter m (fsuc j) = η j

forget₀Hom : (m : ℕ) → GroupHom (Free (suc m)) (Free m)
forget₀Hom m = onLetters (forgetLetter m)

forget₀ : F (suc m) → F m
forget₀ {m} = fst (forget₀Hom m)

forget₀-shift : (g : F m) → forget₀ (shift g) ≡ g
forget₀-shift {m} = agreeOn (compGroupHom (shiftHom m) (forget₀Hom m)) idGroupHom λ _ → refl

forget₀-conj : (w : F (suc m)) → forget₀ (conj w x₀) ≡ ε
forget₀-conj {m} w = Conj.conj-1 (Free m) (forget₀ w)

-- add b does to raised words what b does to words, and fixes x₀.
add-shift : (b : B n) (g : F (suc n)) → shift g ◂ add b ≡ shift (g ◂ b)
add-shift {n} = subgroupInduction _ (λ _ → isPropΠ λ _ → isSetFree _ _)
  (λ g → ◂-1 (shift g) ∙ cong shift (sym (◂-1 g)))
  (λ i g → ◂-σ (shift g) (fsuc i) ∙ step-shift n i g ∙ cong shift (sym (◂-σ g i)))
  (λ b c p q g → cong (shift g ◂_) (add-∙ b c) ∙ ◂-∙ (shift g) (add b) (add c)
    ∙ cong (_◂ add c) (p g) ∙ q (g ◂ b) ∙ cong shift (sym (◂-∙ g b c)))
  (λ b p g → cong (λ h → shift h ◂ sym (add b)) (sym (sym-◂ g b))
    ∙ cong (_◂ sym (add b)) (sym (p (g ◂ sym b))) ∙ ◂-sym (shift (g ◂ sym b)) (add b))

add-x₀ : (b : B n) → x₀ ◂ add b ≡ x₀
add-x₀ {n} = subgroupInduction _ (λ _ → isSetFree _ _)
  (◂-1 x₀)
  (λ i → ◂-σ x₀ (fsuc i))
  (λ b c p q → cong (x₀ ◂_) (add-∙ b c) ∙ ◂-∙ x₀ (add b) (add c) ∙ cong (_◂ add c) p ∙ q)
  (λ b p → cong (_◂ sym (add b)) (sym p) ∙ ◂-sym x₀ (add b))

-- Forgetting strand 0 turns add b into b.
forget₀-add : (b : B n) (g : F (suc (suc n))) → forget₀ (g ◂ add b) ≡ forget₀ g ◂ b
forget₀-add {n} b = agreeOn (compGroupHom (◂Hom (add b)) (forget₀Hom (suc n)))
  (compGroupHom (forget₀Hom (suc n)) (◂Hom b)) λ
  { fzero → cong forget₀ (add-x₀ b) ∙ sym (IsGroupHom.pres1 (◂-hom b))
  ; (fsuc j) → cong forget₀ (add-shift b (η j)) ∙ forget₀-shift (η j ◂ b) }

-- ---------------------------------------------------------------------------
-- What push f does to words
-- ---------------------------------------------------------------------------

private
  -- Forgetting letter 0 after σ₀ is forgetting letter 1.
  forget₁ : (n : ℕ) → F (suc (suc n)) → F (suc n)
  forget₁ n g = forget₀ (step (suc n) fzero g)

  forget₁Hom : (n : ℕ) → GroupHom (Free (suc (suc n))) (Free (suc n))
  forget₁Hom n = compGroupHom (stepHom (suc n) fzero) (forget₀Hom (suc n))

  forget₁-x₀ : (n : ℕ) → forget₁ n x₀ ≡ x₀
  forget₁-x₀ n = Conj.1-conj (Free (suc n)) x₀

  forget₁-shift : (n : ℕ) (g : F (suc n)) → forget₁ n (shift g) ≡ shift (forget₀ g)
  forget₁-shift n = agreeOn (compGroupHom (shiftHom (suc n)) (forget₁Hom n))
    (compGroupHom (forget₀Hom n) (shiftHom n)) λ { fzero → refl ; (fsuc j) → refl }

  -- around (j+1) = σ₀⁻¹ ∙ add (around j) ∙ σ₀
  ◂-around : (n : ℕ) (j : Fin (suc n)) (g : F (suc (suc (suc n))))
    → g ◂ around (suc n) (fsuc j) ≡ step (suc (suc n)) fzero (step⁻ (suc (suc n)) fzero g ◂ add (around n j))
  ◂-around n j g = ◂-∙ g (sym σ₀ ∙ add (around n j)) σ₀ ∙ ◂-σ (g ◂ (sym σ₀ ∙ add (around n j))) fzero
    ∙ cong (step (suc (suc n)) fzero)
        (◂-∙ g (sym σ₀) (add (around n j)) ∙ cong (_◂ add (around n j)) (◂-σ⁻ g fzero))

  ◂-σ₀² : (n : ℕ) (g : F (suc (suc n))) → g ◂ (σ₀ ∙ σ₀) ≡ step (suc n) fzero (step (suc n) fzero g)
  ◂-σ₀² n g = ◂-∙ g σ₀ σ₀ ∙ ◂-σ (g ◂ σ₀) fzero ∙ cong (step (suc n) fzero) (◂-σ g fzero)

  forget₀-around : (n : ℕ) (j : Fin (suc n)) (g : F (suc (suc n))) → forget₀ (g ◂ around n j) ≡ forget₀ g
  forget₀-around n fzero g = cong forget₀ (◂-σ₀² n g)
    ∙ agreeOn (compGroupHom (stepHom (suc n) fzero) (forget₁Hom n)) (forget₀Hom (suc n))
        (λ { fzero → forget₀-conj (conj x₀ (η (fsuc fzero)))
           ; (fsuc fzero) → forget₁-x₀ n
           ; (fsuc (fsuc k)) → refl }) g
  forget₀-around (suc n) (fsuc j) g =
    forget₀ (g ◂ around (suc n) (fsuc j))                  ≡⟨ cong forget₀ (◂-around n j g) ⟩
    forget₁ (suc n) (g' ◂ add (around n j))                ≡⟨ inner g' ⟩
    forget₁ (suc n) g'                                     ≡⟨ cong forget₀ (secEq (stepEquiv _ fzero) g) ⟩
    forget₀ g                                              ∎
    where
    g' = step⁻ (suc (suc n)) fzero g
    inner : ∀ h → forget₁ (suc n) (h ◂ add (around n j)) ≡ forget₁ (suc n) h
    inner = agreeOn (compGroupHom (◂Hom (add (around n j))) (forget₁Hom (suc n))) (forget₁Hom (suc n)) λ
      { fzero → cong (forget₁ (suc n)) (add-x₀ (around n j))
      ; (fsuc k) → cong (forget₁ (suc n)) (add-shift (around n j) (η k))
          ∙ forget₁-shift (suc n) (η k ◂ around n j)
          ∙ cong shift (forget₀-around n j (η k))
          ∙ sym (forget₁-shift (suc n) (η k)) }

-- Forgetting strand 0 makes push f do nothing.
forget₀-push : (f : F (suc n)) (g : F (suc (suc n))) → forget₀ (g ◂ push {n} f) ≡ forget₀ g
forget₀-push {n} = elimWord (λ _ → isPropΠ λ _ → isSetFree _ _)
  (forget₀-around n)
  (λ f f' p q g → cong forget₀ (◂-∙ g (push f) (push f')) ∙ q (g ◂ push f) ∙ p g)
  (λ g → cong forget₀ (◂-1 g))
  (λ f p g → sym (p (g ◂ sym (push f))) ∙ cong forget₀ (sym-◂ g (push f)))

-- push f sends x₀ to a conjugate w x₀ w⁻¹, where w becomes f.
Winds : (n : ℕ) → F (suc n) → B (suc n) → Type
Winds n f b = Σ[ w ∈ F (suc (suc n)) ] (x₀ ◂ b ≡ conj w x₀) × (forget₀ w ≡ f)

private
  winds-around : (n : ℕ) (j : Fin (suc n)) → Winds n (η j) (around n j)
  winds-around n fzero = conj x₀ x₁ , ◂-σ₀² n x₀ , Conj.1-conj (Free (suc n)) x₀
    where x₁ = η (fsuc fzero)
  winds-around (suc n) (fsuc j) = let (w , p , q) = winds-around n j in
    step _ fzero (shift w) ,
    (◂-around n j x₀ ∙ cong (step _ fzero) (add-shift (around n j) x₀ ∙ cong shift p)) ,
    (forget₁-shift (suc n) w ∙ cong shift q)

winds-push : (f : F (suc n)) → ∥ Winds n f (push {n} f) ∥₁
winds-push {n} = elimWord (λ _ → squash₁)
  (λ j → ∣ winds-around n j ∣₁)
  (λ f f' → PT.map2 λ (w , p , q) (w' , p' , q') → (w ◂ push f') · w' ,
    (x₀ ◂ (push f ∙ push f')              ≡⟨ ◂-∙ x₀ (push f) (push f') ∙ cong (_◂ push f') p ⟩
    conj w x₀ ◂ push f'                   ≡⟨ ◂-conj (push f') w x₀ ∙ cong (conj (w ◂ push f')) p' ⟩
    conj (w ◂ push f') (conj w' x₀)       ≡⟨ sym (·-conj (w ◂ push f') w' x₀) ⟩
    conj ((w ◂ push f') · w') x₀          ∎) ,
    cong₂ _·_ (forget₀-push f' w ∙ q) q')
  ∣ ε , ◂-1 x₀ ∙ sym (1-conj x₀) , refl ∣₁
  (λ f → PT.map λ (w , p , q) → let b⁻ = sym (push f) in inv (w ◂ b⁻) ,
    sym (conj⁻ (sym (◂-conj b⁻ w x₀) ∙ cong (_◂ b⁻) (sym p) ∙ ◂-sym x₀ (push f))) ,
    cong inv (forget₀-push (inv f) w ∙ q))

-- ---------------------------------------------------------------------------
-- A word that commutes with x₀ becomes trivial when x₀ is forgotten
-- ---------------------------------------------------------------------------

-- Equality of words can be decided.
_≟_ : Discrete (F m)
_≟_ = discreteFreeGroup λ i j →
  mapDec toℕ-injective (λ i≢j p → i≢j (cong toℕ p)) (discreteℕ (toℕ i) (toℕ j))

-- Words walk on two copies of F m.  The letter x (j+1) multiplies by x j.  The
-- letter x 0 changes the copy, but only at the word 1:
--
--     copy true     · · · — 1 — · · ·
--                           |
--                           | x 0
--                           |
--     copy false    · · · — 1 — · · ·
--
-- So w takes 1 to forget₀ w.  If w commutes with x 0, then x 0 must also change
-- the copy at forget₀ w, and so forget₀ w = 1.
module Walk (m : ℕ) (_≟_ : Discrete (F m)) where
  private
    open GroupStr (snd (Free m)) using (·Assoc ; ·IdL ; ·IdR ; ·InvL ; ·InvR)

    flipIf : {g : F m} → Dec (g ≡ ε) → Bool → Bool
    flipIf (yes _) c = not c
    flipIf (no _) c = c

    flipIf² : {g : F m} (d : Dec (g ≡ ε)) (c : Bool) → flipIf d (flipIf d c) ≡ c
    flipIf² (yes _) c = notnot c
    flipIf² (no _) c = refl

    Place : Type
    Place = Bool × F m

    jump : Place → Place
    jump (c , g) = flipIf (g ≟ ε) c , g

    walkLetter : Fin (suc m) → Place ≃ Place
    walkLetter fzero = isoToEquiv (iso jump jump jump² jump²)
      where
      jump² : ∀ p → jump (jump p) ≡ p
      jump² (c , g) = ΣPathP (flipIf² (g ≟ ε) c , refl)
    walkLetter (fsuc j) = isoToEquiv (iso
      (λ (c , g) → c , g · η j) (λ (c , g) → c , g · inv (η j))
      (λ (c , g) → ΣPathP (refl , sym (·Assoc _ _ _) ∙ cong (g ·_) (·InvL _) ∙ ·IdR g))
      (λ (c , g) → ΣPathP (refl , sym (·Assoc _ _ _) ∙ cong (g ·_) (·InvR _) ∙ ·IdR g)))

    walkHom : GroupHom (Free (suc m)) (SymGroup Place (isSet× isSetBool isSetFree))
    walkHom = onLetters walkLetter

    walk : F (suc m) → Place ≃ Place
    walk = fst walkHom

    walk-word : (w : F (suc m)) (p : Place) → snd (equivFun (walk w) p) ≡ snd p · forget₀ w
    walk-word = elimWord (λ _ → isPropΠ λ _ → isSetFree _ _)
      (λ { fzero p → sym (·IdR _) ; (fsuc j) p → refl })
      (λ v w a b p → b (equivFun (walk v) p) ∙ cong (_· forget₀ w) (a p) ∙ sym (·Assoc _ _ _))
      (λ p → sym (·IdR _))
      (λ w a p → sym (·IdR _) ∙ cong (snd (invEq (walk w) p) ·_) (sym (·InvR (forget₀ w))) ∙ ·Assoc _ _ _
        ∙ cong (_· inv (forget₀ w)) (sym (a (invEq (walk w) p)) ∙ cong snd (secEq (walk w) p)))

    -- If x 0 moves a place, that place is over 1.
    jump-moves : (p : Place) → ¬ jump p ≡ p → snd p ≡ ε
    jump-moves (c , g) moves = decide (g ≟ ε) moves
      where
      decide : (d : Dec (g ≡ ε)) → ¬ (flipIf d c , g) ≡ (c , g) → g ≡ ε
      decide (yes q) _ = q
      decide (no _) moves = ⊥.rec (moves refl)

    jump-1 : ¬ jump (true , ε) ≡ (true , ε)
    jump-1 = decide (ε ≟ ε)
      where
      decide : (d : Dec (ε ≡ ε)) → ¬ (flipIf d true , ε) ≡ (true , ε)
      decide (yes _) q = not≢const true (cong fst q)
      decide (no e) _ = e refl

  commutes-with-x₀ : (w : F (suc m)) → conj w x₀ ≡ x₀ → forget₀ w ≡ ε
  commutes-with-x₀ w h = sym (·IdL _) ∙ sym (walk-word w start) ∙ jump-moves there there-moves
    where
    start there : Place
    start = true , ε
    there = equivFun (walk w) start

    -- w then x₀  is  x₀ then w
    same : jump there ≡ equivFun (walk w) (jump start)
    same = cong (λ g → equivFun (walk g) start) (Conj.conj→ (Free (suc m)) h)

    there-moves : ¬ jump there ≡ there
    there-moves q = jump-1 (sym (retEq (walk w) (jump start))
      ∙ cong (invEq (walk w)) (sym same ∙ q) ∙ retEq (walk w) start)

-- ---------------------------------------------------------------------------
-- The theorem
-- ---------------------------------------------------------------------------

slide-x₀ : (n : ℕ) (k : Fin (suc n)) → x₀ ◂ slide n k ≡ η k
slide-x₀ n fzero = ◂-1 x₀
slide-x₀ (suc n) (fsuc k) = ◂-∙ x₀ (sym σ₀) (add (slide n k))
  ∙ cong (_◂ add (slide n k)) (◂-σ⁻ x₀ fzero)
  ∙ add-shift (slide n k) x₀ ∙ cong shift (slide-x₀ n k)

-- No letter is trivial, not even up to conjugation.
letter≢1 : (w : F m) (j : Fin m) → ¬ ε ≡ conj w (η j)
letter≢1 {m} w j p = snotz (injPos (sym (cong winding letter)))
  where
  letter : ε ≡ η j
  letter = sym (Conj.conj-1 (Free m) (inv w)) ∙ cong (conj (inv w)) p ∙ conj⁻-conj w (η j)

-- THEOREM (Artin).  A braid that fixes every word is trivial.
fixes-all→1 : (n : ℕ) (b : B n) → (∀ g → g ◂ b ≡ g) → b ≡ refl
fixes-all→1 zero b _ = braidInduction (_≡ refl) (λ b → trunc _ _ b refl) refl (λ ()) (λ ()) b
fixes-all→1 (suc n) b fixes = PT.rec (trunc _ _ b refl)
  (λ (k , h , (f , b' , h≡) , b≡) → PT.rec (trunc _ _ b refl)
    (finish k f b' (b≡ ∙ cong (_∙ slide (suc n) k) h≡)) (winds-push f))
  (comb b)
  where
  finish : (k : Fin (suc (suc n))) (f : F (suc n)) (b' : B n)
    → b ≡ (push f ∙ add b') ∙ slide (suc n) k → Winds n f (push f) → b ≡ refl
  finish (fsuc j) f b' b≡ (w , p , _) = ⊥.rec (letter≢1 (forget₀ u) j
    (cong forget₀ (sym (fixes x₀) ∙ moved)))
    where
    s = slide (suc n) (fsuc j)
    u = w ◂ add b' ◂ s
    -- Step 1.
    moved : x₀ ◂ b ≡ conj u (η (fsuc j))
    moved =
      x₀ ◂ b                              ≡⟨ cong (x₀ ◂_) b≡ ∙ ◂-∙ x₀ (push f ∙ add b') s ⟩
      x₀ ◂ (push f ∙ add b') ◂ s          ≡⟨ cong (_◂ s) (◂-∙ x₀ (push f) (add b') ∙ cong (_◂ add b') p) ⟩
      conj w x₀ ◂ add b' ◂ s              ≡⟨ cong (_◂ s) (◂-conj (add b') w x₀ ∙ cong (conj (w ◂ add b')) (add-x₀ b')) ⟩
      conj (w ◂ add b') x₀ ◂ s            ≡⟨ ◂-conj s (w ◂ add b') x₀ ∙ cong (conj u) (slide-x₀ (suc n) (fsuc j)) ⟩
      conj u (η (fsuc j))                 ∎
  finish fzero f b' b≡ (w , p , q) = b≡push ∙ cong (push {n}) f≡1
    where
    b≡' : b ≡ push f ∙ add b'
    b≡' = b≡ ∙ sym (rUnit _)

    -- Step 2.
    b'≡1 : b' ≡ refl
    b'≡1 = fixes-all→1 n b' λ g →
      g ◂ b'                                        ≡⟨ cong (_◂ b') (sym (forget₀-shift g) ∙ sym (forget₀-push f (shift g))) ⟩
      forget₀ (shift g ◂ push f) ◂ b'               ≡⟨ sym (forget₀-add b' (shift g ◂ push f)) ⟩
      forget₀ (shift g ◂ push f ◂ add b')           ≡⟨ cong forget₀ (sym (◂-∙ (shift g) (push f) (add b')) ∙ cong (shift g ◂_) (sym b≡')) ⟩
      forget₀ (shift g ◂ b)                         ≡⟨ cong forget₀ (fixes (shift g)) ∙ forget₀-shift g ⟩
      g                                             ∎

    b≡push : b ≡ push f
    b≡push = b≡' ∙ cong (λ c → push f ∙ add c) b'≡1 ∙ sym (rUnit (push f))

    -- Step 3.
    f≡1 : f ≡ ε
    f≡1 = sym q ∙ Walk.commutes-with-x₀ (suc n) _≟_ w (sym p ∙ cong (x₀ ◂_) (sym b≡push) ∙ fixes x₀)

-- The same, in the words of the library: Artin's homomorphism  B → Aut F  has
-- trivial kernel.
artin-injective : (n : ℕ) → isInjective (artin n)
artin-injective n b p = fixes-all→1 n b λ g → cong (λ e → equivFun (fst e) g) p

-- Two braids are equal as soon as they do the same to every letter.
artin-faithful : (b c : B n) → (∀ k → η k ◂ b ≡ η k ◂ c) → b ≡ c
artin-faithful {n} b c h = GroupTheory.invUniqueL (BraidGroup n) (fixes-all→1 n (b ∙ sym c) λ g →
  ◂-∙ g b (sym c) ∙ cong (_◂ sym c) (agreeOn (◂Hom b) (◂Hom c) h g) ∙ ◂-sym g c)

-- So it can be decided whether two braids are equal: compare what they do to the
-- n+1 letters.
discreteBraid : Discrete (B n)
discreteBraid {n} b c = mapDec (artin-faithful b c) (λ ¬h p → ¬h λ k → cong (η k ◂_) p)
  (decideAll (suc n) (λ k → (η k ◂ b) ≟ (η k ◂ c)))
  where
  decideAll : (m : ℕ) {P : Fin m → Type} → (∀ k → Dec (P k)) → Dec (∀ k → P k)
  decideAll zero d = yes λ ()
  decideAll (suc m) d with d fzero | decideAll m (d ∘ fsuc)
  ... | yes p | yes q = yes λ { fzero → p ; (fsuc k) → q k }
  ... | no ¬p | _     = no λ h → ¬p (h fzero)
  ... | yes _ | no ¬q = no λ h → ¬q (h ∘ fsuc)
