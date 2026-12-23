{-
How a braid acts on a set.

This is the helix over the circle, with BB n in place of the circle.  The helix
puts ℤ over base and lets loop act by the successor.  Here we put a set X over
base and let σ i act by an equivalence e i : X ≃ X.  Univalence turns e i into a
path from X to X, and the family is well defined because the e i satisfy the
braid relations.

Carrying a point of X along a braid b gives the action of b.

    braidAction      equivalences that satisfy the braid relations give a
                     homomorphism from the braid group to the symmetric group of X
    braidInduction   what holds for 1, and survives multiplying by a generator in
                     both directions, holds for every braid
    braidRec         elements of a group G that satisfy the braid relations give
                     a homomorphism from the braid group to G
    braidHom≡        a homomorphism is determined by its values on generators

The last two are the universal property of the textbook presentation.

COUNTING.  n generators, n+1 strands.
ORDER OF COMPOSITION.  p ∙ q and e ∙ₑ f both do the left factor first.

SQUARES are drawn as  Square left right bottom top,  with i to the right and j up:

               top
           ∙ — — — > ∙
           ^         ^            ^
      left |         | right    j |
           |         |            ∙ — >
           ∙ — — — > ∙              i
             bottom
-}
module Braids.Actions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Functions.FunExtEquiv using (funExtNonDep)
open import Cubical.Data.Nat hiding (elim ; _·_)
open import Cubical.Data.Int using (pos ; injPos)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory ; ·GroupAutomorphismR)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.SymmetricGroup using (SymGroup)
open import Cubical.Relation.Nullary using (¬_)

open import Braids.AdjacentSwaps
open import Braids.BraidGroup

private variable
  n : ℕ

-- ---------------------------------------------------------------------------
-- A set with an action, as a family over BB n
-- ---------------------------------------------------------------------------

private
  -- If going right then up equals going up then right, the square of types fills.
  --
  --              ua q
  --          C — — — > D
  --          ^         ^
  --     ua r |         | ua s        s ∘ p = q ∘ r
  --          |         |
  --          A — — — > B
  --              ua p
  uaSquare : {A B C D : Type} (p : A ≃ B) (s : B ≃ D) (r : A ≃ C) (q : C ≃ D)
    → (∀ x → equivFun s (equivFun p x) ≡ equivFun q (equivFun r x))
    → Square (ua r) (ua s) (ua p) (ua q)
  uaSquare p s r q h = compPath→Square
    (sym (uaCompEquiv p s) ∙∙ cong ua (equivEq (funExt h)) ∙∙ uaCompEquiv r q)

  --           ua (p ∙ₑ s)
  --          A — — — > C
  --          ^         ^
  --     refl |         | ua s
  --          |         |
  --          A — — — > B
  --              ua p
  uaTriangle : {A B C : Type} (p : A ≃ B) (s : B ≃ C)
    → Square refl (ua s) (ua p) (ua (p ∙ₑ s))
  uaTriangle p s = compPath→Square (sym (uaCompEquiv p s) ∙ lUnit _)

  -- A square of sets is a square of the underlying types.
  hSetSquare : {A B C D : hSet ℓ-zero} {p : A ≡ B} {q : B ≡ D} {r : C ≡ D} {s : A ≡ C}
    → Square (cong fst p) (cong fst r) (cong fst s) (cong fst q)
    → Square p r s q
  hSetSquare = ΣSquareSet (λ _ → isProp→isSet isPropIsSet)

module _ {n : ℕ} (X : hSet ℓ-zero) (e : Fin n → ⟨ X ⟩ ≃ ⟨ X ⟩)
  (e-commute : ∀ i j → Far i j → ∀ x →
    equivFun (e j) (equivFun (e i) x) ≡ equivFun (e i) (equivFun (e j) x))
  (e-braid : ∀ i j → Adj i j → ∀ x →
    equivFun (e i) (equivFun (e j) (equivFun (e i) x)) ≡ equivFun (e j) (equivFun (e i) (equivFun (e j) x)))
  where

  private
    path : ⟨ X ⟩ ≃ ⟨ X ⟩ → X ≡ X
    path f = TypeOfHLevel≡ 2 (ua f)

  -- X over base; going round σ i applies e i.  The squares over the relations
  -- have the same shape as in BB n, with e i for σ i.
  actionFamily : BB n → hSet ℓ-zero
  actionFamily base = X
  actionFamily (σ i k) = path (e i) k
  actionFamily (commute i j f k l) = hSetSquare
    {p = path (e j)} {q = path (e i)} {r = path (e j)} {s = path (e i)}
    (uaSquare (e i) (e j) (e j) (e i) (e-commute i j f)) k l
  actionFamily (pair i j a k) = path (e i ∙ₑ e j) k
  actionFamily (pair-fill i j a k l) = hSetSquare
    {p = refl} {q = path (e i ∙ₑ e j)} {r = path (e j)} {s = path (e i)}
    (uaTriangle (e i) (e j)) k l
  actionFamily (braid i j a k l) = hSetSquare
    {p = path (e j)} {q = path (e i ∙ₑ e j)} {r = path (e i)} {s = path (e i ∙ₑ e j)}
    (uaSquare (e i ∙ₑ e j) (e i) (e j) (e i ∙ₑ e j) (e-braid i j a)) k l
  actionFamily (trunc x y p q r s i j k) = isGroupoidHSet _ _ _ _
    (cong (cong actionFamily) r) (cong (cong actionFamily) s) i j k

  braidAction : GroupHom (BraidGroup n) (SymGroup ⟨ X ⟩ (str X))
  braidAction = substEquiv (λ x → ⟨ actionFamily x ⟩)
    , makeIsGroupHom λ p q → equivEq (funExt (substComposite (λ x → ⟨ actionFamily x ⟩) p q))

  braidAction-σ : ∀ i → fst braidAction (σ i) ≡ e i
  braidAction-σ i = equivEq (funExt (uaβ (e i)))

-- ---------------------------------------------------------------------------
-- The generators generate
-- ---------------------------------------------------------------------------

module _ {n : ℕ} (Q : B n → Type) (isPropQ : ∀ b → isProp (Q b))
  (Q1 : Q refl)
  (Qσ : (i : Fin n) (b : B n) → Q b → Q (b ∙ σ i))
  (Qσ⁻ : (i : Fin n) (b : B n) → Q (b ∙ σ i) → Q b)
  where

  private
    Q' : B n → hProp ℓ-zero
    Q' b = Q b , isPropQ b

    step : (i : Fin n) (b : B n) → Q' b ≡ Q' (b ∙ σ i)
    step i b = Σ≡Prop (λ _ → isPropIsProp) (hPropExt (isPropQ b) (isPropQ (b ∙ σ i)) (Qσ i b) (Qσ⁻ i b))

    over : (i : Fin n) {b c : B n} → PathP (λ k → base ≡ σ i k) b c → Q' b ≡ Q' c
    over i {b} p = step i b ∙ cong Q' (sym (substInPathsL (σ i) b) ∙ fromPathP p)

    -- Q spreads to a family over all paths that start at base.
    Q̂ : (x : BB n) → base ≡ x → hProp ℓ-zero
    Q̂ = BB-elimSet (λ x → isSetΠ λ _ → isSetHProp) Q' λ i → funExtNonDep (over i)

  -- Slide from refl to b along b itself.  At time k the path runs from base to
  -- b k; it is the row at height k of this square:
  --
  --             b
  --         ∙ — — — > ∙
  --         ^         ^         ^
  --    refl |         | b     k |
  --         |         |         ∙ — >
  --         ∙ — — — > ∙           j
  --            refl
  braidInduction : ∀ b → Q b
  braidInduction b = transport (λ k → ⟨ Q̂ (b k) (λ j → b (j ∧ k)) ⟩) Q1

-- The same for a property that defines a subgroup.
subgroupInduction : (Q : B n → Type) → (∀ b → isProp (Q b))
  → Q refl → (∀ i → Q (σ i)) → (∀ b c → Q b → Q c → Q (b ∙ c)) → (∀ b → Q b → Q (sym b))
  → ∀ b → Q b
subgroupInduction Q isPropQ Q1 Qσ Q∙ Q⁻ = braidInduction Q isPropQ Q1
  (λ i b q → Q∙ b (σ i) q (Qσ i))
  (λ i b q → subst Q (sym (assoc _ _ _) ∙ cong (b ∙_) (rCancel (σ i)) ∙ sym (rUnit b))
    (Q∙ (b ∙ σ i) (sym (σ i)) q (Q⁻ (σ i) (Qσ i))))

-- ---------------------------------------------------------------------------
-- The universal property
-- ---------------------------------------------------------------------------

-- G acts on itself: σ i multiplies by g i on the right.  A braid goes to the
-- place where it carries 1.
module _ {n : ℕ} (G : Group ℓ-zero) (open GroupStr (snd G)) (g : Fin n → ⟨ G ⟩)
  (g-commute : ∀ i j → Far i j → g i · g j ≡ g j · g i)
  (g-braid : ∀ i j → Adj i j → g i · (g j · g i) ≡ g j · (g i · g j))
  where

  private
    three : ∀ x a b c → ((x · a) · b) · c ≡ x · (a · (b · c))
    three x a b c = sym (·Assoc _ _ _) ∙ sym (·Assoc _ _ _)

    times : Fin n → ⟨ G ⟩ ≃ ⟨ G ⟩
    times i = isoToEquiv (·GroupAutomorphismR G (g i))

    times-commute : ∀ i j → Far i j → ∀ x → (x · g i) · g j ≡ (x · g j) · g i
    times-commute i j f x = sym (·Assoc _ _ _) ∙ cong (x ·_) (g-commute i j f) ∙ ·Assoc _ _ _

    times-braid : ∀ i j → Adj i j → ∀ x → ((x · g i) · g j) · g i ≡ ((x · g j) · g i) · g j
    times-braid i j a x = three _ _ _ _ ∙ cong (x ·_) (g-braid i j a) ∙ sym (three _ _ _ _)

    act : GroupHom (BraidGroup n) (SymGroup ⟨ G ⟩ is-set)
    act = braidAction (⟨ G ⟩ , is-set) times times-commute times-braid

    _◂_ : ⟨ G ⟩ → B n → ⟨ G ⟩
    x ◂ b = equivFun (fst act b) x

    ◂-∙ : ∀ x b c → x ◂ (b ∙ c) ≡ (x ◂ b) ◂ c
    ◂-∙ x b c = cong (λ f → equivFun f x) (IsGroupHom.pres· (snd act) b c)

    ◂-σ : ∀ x i → x ◂ σ i ≡ x · g i
    ◂-σ x i = cong (λ f → equivFun f x) 
      (braidAction-σ (⟨ G ⟩ , is-set) times times-commute times-braid i)

    ◂-step : ∀ x b i → x ◂ (b ∙ σ i) ≡ (x ◂ b) · g i
    ◂-step x b i = ◂-∙ x b (σ i) ∙ ◂-σ _ i

    ◂-1 : ∀ x → x ◂ refl ≡ x
    ◂-1 x = cong (λ f → equivFun f x) (IsGroupHom.pres1 (snd act))

    -- The action of b multiplies by the element 1 ◂ b.
    ◂-times : ∀ b x → x ◂ b ≡ x · (1g ◂ b)
    ◂-times = braidInduction _ (λ _ → isPropΠ λ _ → is-set _ _)
      (λ x → ◂-1 x ∙ sym (cong (x ·_) (◂-1 1g) ∙ ·IdR x))
      (λ i b h x → ◂-step x b i ∙ cong (_· g i) (h x) ∙ sym (·Assoc _ _ _)
        ∙ cong (x ·_) (sym (◂-step 1g b i)))
      (λ i b h x → GroupTheory.·CancelR G (g i)
        (sym (◂-step x b i) ∙ h x ∙ cong (x ·_) (◂-step 1g b i) ∙ ·Assoc _ _ _))

  braidRec : GroupHom (BraidGroup n) G
  braidRec = (1g ◂_) , makeIsGroupHom λ b c → ◂-∙ 1g b c ∙ ◂-times c _

  braidRec-σ : ∀ i → fst braidRec (σ i) ≡ g i
  braidRec-σ i = ◂-σ 1g i ∙ ·IdL _

module _ {n : ℕ} {G : Group ℓ-zero} (φ ψ : GroupHom (BraidGroup n) G) where
  open GroupStr (snd G)

  braidHom≡ : (∀ i → fst φ (σ i) ≡ fst ψ (σ i)) → ∀ b → fst φ b ≡ fst ψ b
  braidHom≡ h = braidInduction _ (λ _ → is-set _ _)
    (IsGroupHom.pres1 (snd φ) ∙ sym (IsGroupHom.pres1 (snd ψ)))
    (λ i b p → φ· b (σ i) ∙ cong₂ _·_ p (h i) ∙ sym (ψ· b (σ i)))
    (λ i b p → GroupTheory.·CancelR G (fst ψ (σ i))
      (cong (_ ·_) (sym (h i)) ∙ sym (φ· b (σ i)) ∙ p ∙ ψ· b (σ i)))
    where
    φ· = IsGroupHom.pres· (snd φ)
    ψ· = IsGroupHom.pres· (snd ψ)

-- ---------------------------------------------------------------------------
-- Example: count the letters of a braid.  This shows that σᵢ² is not 1.
-- ---------------------------------------------------------------------------

exponentSum : (n : ℕ) → GroupHom (BraidGroup n) ℤGroup
exponentSum n = braidRec ℤGroup (λ _ → pos 1) (λ _ _ _ → refl) (λ _ _ _ → refl)

exponentSum-σ : (n : ℕ) (i : Fin n) → fst (exponentSum n) (σ i) ≡ pos 1
exponentSum-σ n = braidRec-σ ℤGroup (λ _ → pos 1) (λ _ _ _ → refl) (λ _ _ _ → refl)

σ²≢1 : (i : Fin n) → ¬ σ {n} i ∙ σ i ≡ refl
σ²≢1 {n} i p = snotz (injPos (sym sum ∙ cong (fst ε) p ∙ IsGroupHom.pres1 (snd ε)))
  where
  ε = exponentSum n
  sum : fst ε (σ i ∙ σ i) ≡ pos 2
  sum = IsGroupHom.pres· (snd ε) (σ i) (σ i) ∙ cong₂ (GroupStr._·_ (snd ℤGroup)) (exponentSum-σ n i) (exponentSum-σ n i)
