{-
The pure braid group splits.  Forgetting strand 0 gives a short exact sequence

    1 → F (suc n) → P (suc n) → P n → 1
          push         drop

with a section  add : P n → P (suc n).  So every pure braid is, in exactly one
way, a word f for strand 0 to run along, followed by a pure braid of the other
strands:

    p  =  push f ∙ add q

and moving add q past push g changes g by Artin's action.  In words: the pure
braid group on n+2 strands is a semidirect product of the free group on n+1
letters and the pure braid group on n+1 strands.

COUNTING.  P (suc n) has n+2 strands: strand 0 and n+1 others.  The free group
has one letter for each of the others.

THE MAP drop.  Forgetting a strand is not a homomorphism on all braids, only on
those that bring strand 0 back.  It is defined by combing (Braids.Combing): a
pure braid is  push f ∙ add b,  and drop gives b.  This is well defined because
the pieces of a combed braid are unique (isPropCombed).  Uniqueness uses Artin's
theorem twice: b is fixed by what it does to the letters, and push is injective.
-}
module Braids.Splitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.Nat using (ℕ ; suc ; znots ; injSuc)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin ; fzero ; fsuc ; toℕ ; toℕ-injective ; isSetFin)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Exact using (im∈ker ; ker∈im)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.HITs.FreeGroup using (η ; ε ; _·_ ; inv)
  renaming (trunc to isSetFree ; elimProp to elimWord)
open import Cubical.HITs.PropositionalTruncation as PT using (∣_∣₁)
open import Cubical.Relation.Nullary using (¬_)

open import Braids.ShortExact
open import Braids.AdjacentSwaps using (swapFun)
open import Braids.BraidGroup
open import Braids.Actions
open import Braids.Conjugation
open import Braids.Permutation
open import Braids.PureBraidGroup
open import Braids.ArtinAction using (Free ; F ; shift ; _◂_ ; ◂-1 ; ◂-∙ ; sym-◂)
open import Braids.Combing
open import Braids.ArtinFaithful
  using (x₀ ; forget₀ ; forget₀-shift ; forget₀-add ; forget₀-push ; winds-push ; module Walk ; _≟_ ;
         artin-faithful)

private variable
  n : ℕ

private
  module C {n : ℕ} = Conj (BraidGroup n)

-- ---------------------------------------------------------------------------
-- Where strands go
-- ---------------------------------------------------------------------------

-- A braid b is pure if every strand ends where it starts.
isPure : B n → Type
isPure b = permOf b ≡ idEquiv _

-- The place where the strand that starts at k ends.  It is opaque: Agda cannot
-- find b from perm b, and unfolding it to transports made checking very slow.
opaque
  perm : B n → Fin (suc n) → Fin (suc n)
  perm b = equivFun (permOf b)

  perm-refl : (k : Fin (suc n)) → perm refl k ≡ k
  perm-refl = transportRefl

  perm-∙ : (b c : B n) (k : Fin (suc n)) → perm (b ∙ c) k ≡ perm c (perm b k)
  perm-∙ b c k = cong (λ e → equivFun e k) (permOf-∙ b c)

  perm-σ : (i : Fin n) (k : Fin (suc n)) → perm (σ i) k ≡ swapFun i k
  perm-σ i k = cong (λ e → equivFun e k) (permOf-σ i)

  pure→ : (b : B n) → isPure b → ∀ k → perm b k ≡ k
  pure→ b h k = cong (λ e → equivFun e k) h

  →pure : (b : B n) → (∀ k → perm b k ≡ k) → isPure b
  →pure b h = equivEq (funExt h)

private
  perm-sym : (b : B n) (k : Fin (suc n)) → perm (sym b) (perm b k) ≡ k
  perm-sym b k = sym (perm-∙ b (sym b) k) ∙ cong (λ c → perm c k) (rCancel b) ∙ perm-refl k

  fsuc-injective : {j k : Fin n} → fsuc j ≡ fsuc k → j ≡ k
  fsuc-injective p = toℕ-injective (injSuc (cong toℕ p))

  fzero≢fsuc : {k : Fin n} → ¬ fzero ≡ fsuc k
  fzero≢fsuc p = znots (cong toℕ p)

-- add b keeps strand 0 in place and moves the others as b does.
perm-add-0 : (b : B n) → perm (add b) fzero ≡ fzero
perm-add-0 = subgroupInduction _ (λ _ → isSetFin _ _)
  (perm-refl fzero)
  (λ i → perm-σ (fsuc i) fzero)
  (λ b c p q → cong (λ x → perm x fzero) (add-∙ b c) ∙ perm-∙ (add b) (add c) fzero
    ∙ cong (perm (add c)) p ∙ q)
  (λ b p → cong (perm (sym (add b))) (sym p) ∙ perm-sym (add b) fzero)

perm-add-suc : (b : B n) (k : Fin (suc n)) → perm (add b) (fsuc k) ≡ fsuc (perm b k)
perm-add-suc = subgroupInduction _ (λ _ → isPropΠ λ _ → isSetFin _ _)
  (λ k → perm-refl (fsuc k) ∙ cong fsuc (sym (perm-refl k)))
  (λ i k → perm-σ (fsuc i) (fsuc k) ∙ cong fsuc (sym (perm-σ i k)))
  (λ b c p q k → cong (λ x → perm x (fsuc k)) (add-∙ b c) ∙ perm-∙ (add b) (add c) (fsuc k)
    ∙ cong (perm (add c)) (p k) ∙ q (perm b k) ∙ cong fsuc (sym (perm-∙ b c k)))
  (λ b p k → let j = perm (sym b) k in
    cong (λ x → perm (sym (add b)) (fsuc x)) (sym (perm-sym (sym b) k))
    ∙ cong (perm (sym (add b))) (sym (p j)) ∙ perm-sym (add b) (fsuc j))

-- slide k takes strand 0 to place k.
perm-slide : (n : ℕ) (k : Fin (suc n)) → perm (slide n k) fzero ≡ k
perm-slide n fzero = perm-refl fzero
perm-slide (suc n) (fsuc k) = perm-∙ (sym σ₀) (add s) fzero
  ∙ cong (perm (add s)) (cong (perm (sym σ₀)) (sym (perm-σ fzero (fsuc fzero))) ∙ perm-sym σ₀ (fsuc fzero))
  ∙ perm-add-suc s fzero ∙ cong fsuc (perm-slide n k)
  where s = slide n k

-- ---------------------------------------------------------------------------
-- Which braids are pure
-- ---------------------------------------------------------------------------

isPropIsPure : (b : B n) → isProp (isPure b)
isPropIsPure b = isOfHLevel≃ 2 isSetFin isSetFin _ _

pure-conj : (a c : B n) → isPure c → isPure (C.conj a c)
pure-conj a c h = →pure (C.conj a c) λ k → perm-∙ (a ∙ c) (sym a) k
  ∙ cong (perm (sym a)) (perm-∙ a c k ∙ pure→ c h (perm a k)) ∙ perm-sym a k

pure-add : (b : B n) → isPure b → isPure (add b)
pure-add b h = →pure (add b) λ
  { fzero → perm-add-0 b
  ; (fsuc k) → perm-add-suc b k ∙ cong fsuc (pure→ b h k) }

-- If add b is pure, so is b.
pure-add⁻ : (b : B n) → isPure (add b) → isPure b
pure-add⁻ b h = →pure b λ k → fsuc-injective (sym (perm-add-suc b k) ∙ pure→ (add b) h (fsuc k))

-- Strand 0 comes back from every trip around the others.
pure-push : (f : F (suc n)) → isPure (push {n} f)
pure-push {n} = elimWord (λ f → isPropIsPure (push f))
  (around-pure n)
  (λ f g p q → permOf-∙ (push f) (push g) ∙ cong₂ _∙ₑ_ p q ∙ compEquivIdEquiv _)
  (→pure refl perm-refl)
  (λ f p → →pure (sym (push f)) λ k → cong (perm (sym (push f))) (sym (pure→ (push f) p k)) ∙ perm-sym (push f) k)
  where
  around-pure : (n : ℕ) (j : Fin (suc n)) → isPure (around n j)
  around-pure n fzero = permOf-σ² fzero
  around-pure (suc n) (fsuc j) = pure-conj (sym σ₀) (add (around n j)) (pure-add (around n j) (around-pure n j))

-- ---------------------------------------------------------------------------
-- The pieces of a combed braid are unique
-- ---------------------------------------------------------------------------

-- push is injective.  Its kernel is trivial: if push f = 1, the word w with
-- x₀ ◂ push f = w x₀ w⁻¹ commutes with x₀, so f, which is w without x₀, is 1.
push-injective : (n : ℕ) → isInjective (pushHom n)
push-injective n f h = PT.rec (isSetFree _ _)
  (λ (w , p , q) → sym q ∙ Walk.commutes-with-x₀ (suc n) _≟_ w (sym p ∙ cong (x₀ ◂_) h ∙ ◂-1 x₀))
  (winds-push f)

-- In  h = push f ∙ add b,  the braid b is what h does to the other letters.
rest-acts : {h : B (suc n)} (c : Combed n h) (g : F (suc n)) → g ◂ fst (snd c) ≡ forget₀ (shift g ◂ h)
rest-acts {h = h} (f , b , p) g =
  g ◂ b                                  ≡⟨ cong (_◂ b) (sym (forget₀-shift g) ∙ sym (forget₀-push f (shift g))) ⟩
  forget₀ (shift g ◂ push f) ◂ b         ≡⟨ sym (forget₀-add b (shift g ◂ push f)) ⟩
  forget₀ (shift g ◂ push f ◂ add b)     ≡⟨ cong forget₀ (sym (◂-∙ (shift g) (push f) (add b)) ∙ cong (shift g ◂_) (sym p)) ⟩
  forget₀ (shift g ◂ h)                  ∎

-- THEOREM.  A braid can be combed in at most one way.
isPropCombed : (h : B (suc n)) → isProp (Combed n h)
isPropCombed {n} h (f , b , p) (g , c , q) =
  ΣPathP {B = λ _ f → Σ[ b ∈ B n ] h ≡ push f ∙ add b} (f≡g ,
    ΣPathP {B = λ i b → h ≡ push (f≡g i) ∙ add b} (b≡c ,
      isProp→PathP (λ i → trunc base base h (push (f≡g i) ∙ add (b≡c i))) p q))
  where
  b≡c : b ≡ c
  b≡c = artin-faithful b c λ k → rest-acts (f , b , p) (η k) ∙ sym (rest-acts (g , c , q) (η k))

  pf≡pg : push f ≡ push g
  pf≡pg = GroupTheory.·CancelR (BraidGroup (suc n)) (add c)
    (cong (λ x → push f ∙ add x) (sym b≡c) ∙ sym p ∙ q)

  f≡g : f ≡ g
  f≡g = GroupTheory.invUniqueL (Free (suc n))
      (push-injective n (f · inv g) (cong (_∙ sym (push g)) pf≡pg ∙ rCancel (push g)))
    ∙ GroupTheory.invInv (Free (suc n)) g

-- The braid of the other strands.
rest : {h : B (suc n)} → Combed n h → B n
rest (_ , b , _) = b

rest≡ : {h h' : B (suc n)} (c : Combed n h) (c' : Combed n h') → h ≡ h' → rest c ≡ rest c'
rest≡ c c' e i = rest (isProp→PathP (λ i → isPropCombed (e i)) c c' i)

-- A combed braid keeps strand 0 in place.
perm-combed : {h : B (suc n)} → Combed n h → perm h fzero ≡ fzero
perm-combed (f , b , p) = cong (λ x → perm x fzero) p ∙ perm-∙ (push f) (add b) fzero
  ∙ cong (perm (add b)) (pure→ (push f) (pure-push f) fzero) ∙ perm-add-0 b

-- THEOREM.  A pure braid can be combed with no slide.
opaque
  pure→combed : (b : B (suc n)) → isPure b → Combed n b
  pure→combed {n} b pb = PT.rec (isPropCombed b) noSlide (comb b)
    where
    noSlide : Comb n b → Combed n b
    noSlide (fzero , h , c , b≡) = subst (Combed n) (rUnit h ∙ sym b≡) c
    noSlide (fsuc j , h , c , b≡) = ⊥.rec (fzero≢fsuc
      (sym (pure→ b pb fzero) ∙ cong (λ x → perm x fzero) b≡ ∙ perm-∙ h s fzero
        ∙ cong (perm s) (perm-combed c) ∙ perm-slide (suc n) (fsuc j)))
      where
      s : B (suc n)
      s = slide (suc n) (fsuc j)

-- ---------------------------------------------------------------------------
-- The three homomorphisms
-- ---------------------------------------------------------------------------

-- The braid of a pure braid.
toBraid : P n → B n
toBraid {n} = fst (forget n)

toBraid-∙ : (p q : P n) → toBraid (p ∙ q) ≡ toBraid p ∙ toBraid q
toBraid-∙ p q = cong-∙ fst p q

-- Strand 0 runs around the others.
pushFun : F (suc n) → P (suc n)
pushFun f = makePure (push f) (pure-push f)

pushP : (n : ℕ) → GroupHom (Free (suc n)) (PureBraidGroup (suc n))
pushP n = pushFun , makeIsGroupHom λ f g →
  forget-injective _ _ (sym (toBraid-∙ (pushFun f) (pushFun g)))

-- A new strand 0 that does not move.
addFun : P n → P (suc n)
addFun p = makePure (add (toBraid p)) (pure-add (toBraid p) (permOf-forget p))

addP : (n : ℕ) → GroupHom (PureBraidGroup n) (PureBraidGroup (suc n))
addP n = addFun , makeIsGroupHom λ p q →
  forget-injective _ _ (cong add (toBraid-∙ p q) ∙ add-∙ (toBraid p) (toBraid q)
    ∙ sym (toBraid-∙ (addFun p) (addFun q)))

-- Comb a pure braid.
combP : (p : P (suc n)) → Combed n (toBraid p)
combP p = pure→combed (toBraid p) (permOf-forget p)

private
  pure-rest : (p : P (suc n)) → isPure (rest (combP p))
  pure-rest p = let (f , b , e) = combP p in pure-add⁻ b (→pure (add b) λ k →
    cong (perm (add b)) (sym (pure→ (push f) (pure-push f) k)) ∙ sym (perm-∙ (push f) (add b) k)
    ∙ cong (λ x → perm x k) (sym e) ∙ pure→ (toBraid p) (permOf-forget p) k)

  dropFun : P (suc n) → P n
  dropFun p = makePure (rest (combP p)) (pure-rest p)

-- Forget strand 0.
drop : (n : ℕ) → GroupHom (PureBraidGroup (suc n)) (PureBraidGroup n)
drop n = dropFun , makeIsGroupHom λ p q → forget-injective _ _
  (rest≡ (combP (p ∙ q)) (combed-∙ (combP p) (combP q)) (toBraid-∙ p q)
    ∙ sym (toBraid-∙ (dropFun p) (dropFun q)))

-- ---------------------------------------------------------------------------
-- THEOREM.  The sequence splits
-- ---------------------------------------------------------------------------

-- Forgetting the strand that add put in gives back the braid.
drop-add : (q : P n) → fst (drop n) (fst (addP n) q) ≡ q
drop-add {n} q = forget-injective _ _ (rest≡ (combP (fst (addP n) q)) (combed-add (toBraid q)) refl)

drop-push : (f : F (suc n)) → fst (drop n) (fst (pushP n) f) ≡ refl
drop-push {n} f = forget-injective _ _ (rest≡ (combP (fst (pushP n) f)) (combed-push f) refl)

open IsShortExact

-- 1 → F (suc n) → P (suc n) → P n → 1 is short exact.
freeSequence : (n : ℕ) → IsShortExact (pushP n) (drop n)
freeSequence n .injective f h = push-injective n f (cong toBraid h)
freeSequence n .image≡kernel p .im∈ker = PT.rec (isPropIsInKer (drop n) p)
  λ (f , e) → cong (fst (drop n)) (sym e) ∙ drop-push f
freeSequence n .image≡kernel p .ker∈im h = let (f , b , e) = combP p in
  ∣ f , forget-injective _ _ (sym (e ∙ cong (λ x → push f ∙ add x) (cong toBraid h) ∙ sym (rUnit (push f)))) ∣₁
freeSequence n .surjective q = ∣ fst (addP n) q , drop-add q ∣₁

-- Every pure braid is  push f ∙ add q  for exactly one f and q.
pureSplitting : (n : ℕ) → Iso (P (suc n)) (F (suc n) × P n)
pureSplitting n = iso
  (λ p → fst (combP p) , fst (drop n) p)
  (λ (f , q) → fst (pushP n) f ∙ fst (addP n) q)
  (λ (f , q) → let p = fst (pushP n) f ∙ fst (addP n) q
                   c : Combed n (toBraid p)
                   c = f , toBraid q , toBraid-∙ (fst (pushP n) f) (fst (addP n) q)
                   same : combP p ≡ c
                   same = isPropCombed _ (combP p) c in
    ΣPathP (cong fst same , forget-injective _ _ (cong rest same)))
  (λ p → let (f , b , e) = combP p in forget-injective _ _
    (toBraid-∙ (fst (pushP n) f) (fst (addP n) (dropFun p)) ∙ sym e))

-- Moving add q past push g changes g by Artin's action:
--
--     add q ∙ push g  =  push (g ◂ q⁻¹) ∙ add q
--
-- so P (suc n) is the semidirect product of F (suc n) and P n.
add-push : (q : P n) (g : F (suc n))
  → fst (addP n) q ∙ fst (pushP n) g ≡ fst (pushP n) (g ◂ sym (toBraid q)) ∙ fst (addP n) q
add-push {n} q g = forget-injective _ _
  (toBraid-∙ (fst (addP n) q) (fst (pushP n) g)
    ∙ C.conj→ (cong (λ w → C.conj (add b) (push w)) (sym (sym-◂ g b)) ∙ move b (g ◂ sym b))
    ∙ sym (toBraid-∙ (fst (pushP n) (g ◂ sym b)) (fst (addP n) q)))
  where b = toBraid q
