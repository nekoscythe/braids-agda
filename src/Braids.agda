module Braids where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.Structure
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence
open import Cubical.Functions.FunExtEquiv
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin

-- n generators, so n+1 strands.  Side conditions compute; no inequality proofs.
Far Adj : ∀ {n} → Fin n → Fin n → Type
Far {suc (suc (suc n))} fzero (fsuc (fsuc j)) = ⊤
Far {suc n} (fsuc i) (fsuc j) = Far i j
Far {_} _ _ = ⊥
Adj {suc (suc n)} fzero (fsuc fzero) = ⊤
Adj {suc n} (fsuc i) (fsuc j) = Adj i j
Adj {_} _ _ = ⊥

data BB (n : ℕ) : Type where
  base  : BB n
  gen   : Fin n → base ≡ base
  far   : ∀ i j → Far i j → Square (gen j) (gen j) (gen i) (gen i)
  two   : ∀ i j → Adj i j → base ≡ base
  tri   : ∀ i j (a : Adj i j) → Square refl (gen j) (gen i) (two i j a)
  braid : ∀ i j (a : Adj i j) → Square (gen j) (gen i) (two i j a) (two i j a)
  trunc : isGroupoid (BB n)

-- swapping strands i and i+1
sw : ∀ {n} → Fin n → Fin (suc n) → Fin (suc n)
sw {suc n} fzero fzero = fsuc fzero
sw {suc n} fzero (fsuc fzero) = fzero
sw {suc n} fzero (fsuc (fsuc k)) = fsuc (fsuc k)
sw {suc n} (fsuc i) fzero = fzero
sw {suc n} (fsuc i) (fsuc k) = fsuc (sw i k)

sw² : ∀ {n} (i : Fin n) k → sw i (sw i k) ≡ k
sw² {suc n} fzero fzero = refl
sw² {suc n} fzero (fsuc fzero) = refl
sw² {suc n} fzero (fsuc (fsuc k)) = refl
sw² {suc n} (fsuc i) fzero = refl
sw² {suc n} (fsuc i) (fsuc k) = cong fsuc (sw² i k)

swFar : ∀ {n} (i j : Fin n) → Far i j → ∀ k → sw j (sw i k) ≡ sw i (sw j k)
swFar {suc (suc (suc n))} fzero (fsuc (fsuc j)) _ fzero = refl
swFar {suc (suc (suc n))} fzero (fsuc (fsuc j)) _ (fsuc fzero) = refl
swFar {suc (suc (suc n))} fzero (fsuc (fsuc j)) _ (fsuc (fsuc k)) = refl
swFar {suc (suc (suc n))} (fsuc i) (fsuc j) f fzero = refl
swFar {suc (suc (suc n))} (fsuc i) (fsuc j) f (fsuc k) = cong fsuc (swFar i j f k)
swFar {suc (suc zero)} (fsuc i) (fsuc j) f fzero = refl
swFar {suc (suc zero)} (fsuc i) (fsuc j) f (fsuc k) = cong fsuc (swFar i j f k)

swBraid : ∀ {n} (i j : Fin n) → Adj i j → ∀ k → sw i (sw j (sw i k)) ≡ sw j (sw i (sw j k))
swBraid {suc (suc n)} fzero (fsuc fzero) _ fzero = refl
swBraid {suc (suc n)} fzero (fsuc fzero) _ (fsuc fzero) = refl
swBraid {suc (suc n)} fzero (fsuc fzero) _ (fsuc (fsuc fzero)) = refl
swBraid {suc (suc n)} fzero (fsuc fzero) _ (fsuc (fsuc (fsuc k))) = refl
swBraid {suc (suc n)} (fsuc i) (fsuc j) a fzero = refl
swBraid {suc (suc n)} (fsuc i) (fsuc j) a (fsuc k) = cong fsuc (swBraid i j a k)

e : ∀ {n} → Fin n → Fin (suc n) ≃ Fin (suc n)
e i = isoToEquiv (iso (sw i) (sw i) (sw² i) (sw² i))

compSq : ∀ {A B C D : Type} (p : A ≃ B) (s : B ≃ D) (r : A ≃ C) (q : C ≃ D)
  → (∀ x → equivFun s (equivFun p x) ≡ equivFun q (equivFun r x))
  → Square (ua r) (ua s) (ua p) (ua q)
compSq p s r q h = compPath→Square
  (sym (uaCompEquiv p s) ∙∙ cong ua (equivEq (funExt h)) ∙∙ uaCompEquiv r q)

triSq : ∀ {A B C : Type} (p : A ≃ B) (s : B ≃ C) → Square refl (ua s) (ua p) (ua (p ∙ₑ s))
triSq p s = compPath→Square (sym (uaCompEquiv p s) ∙ lUnit _)

FS : ∀ n → hSet ℓ-zero
FS n = Fin (suc n) , isSetFin

up : ∀ n → Fin (suc n) ≃ Fin (suc n) → FS n ≡ FS n
up n f i = ua f i , isProp→PathP (λ i → isPropIsSet {A = ua f i}) (isSetFin {suc n}) (isSetFin {suc n}) i

-- the strands of a braid, as a family of sets over BB n
strands : ∀ {n} → BB n → hSet ℓ-zero
strands {n} base = FS n
strands {n} (gen i k) = up n (e {n} i) k
strands {n} (far i j f k l) = sq k l , isProp→SquareP (λ k l → isPropIsSet {A = sq k l})
    (cong snd (up n (e {n} i))) (cong snd (up n (e {n} i))) (cong snd (up n (e {n} j))) (cong snd (up n (e {n} j))) k l
  where sq = compSq (e {n} i) (e {n} j) (e {n} j) (e {n} i) (swFar {n} i j f)
strands {n} (two i j a k) = up n (e {n} i ∙ₑ e {n} j) k
strands {n} (tri i j a k l) = sq k l , isProp→SquareP (λ k l → isPropIsSet {A = sq k l})
    (cong snd (up n (e {n} i))) (cong snd (up n (e {n} i ∙ₑ e {n} j))) refl (cong snd (up n (e {n} j))) k l
  where sq = triSq (e {n} i) (e {n} j)
strands {n} (braid i j a k l) = sq k l , isProp→SquareP (λ k l → isPropIsSet {A = sq k l})
    (cong snd (up n (e {n} i ∙ₑ e {n} j))) (cong snd (up n (e {n} i ∙ₑ e {n} j))) (cong snd (up n (e {n} j))) (cong snd (up n (e {n} i))) k l
  where sq = compSq (e {n} i ∙ₑ e {n} j) (e {n} i) (e {n} j) (e {n} i ∙ₑ e {n} j) (swBraid {n} i j a)
strands (trunc x y p q r s i j k) =
  (isOfHLevelTypeOfHLevel 2) _ _ _ _ (cong (cong strands) r) (cong (cong strands) s) i j k

-- braid group, and the permutation of a braid
B : ℕ → Type
B n = Path (BB n) base base

perm : ∀ {n} → B n → Fin (suc n) → Fin (suc n)
perm {n} b = subst (λ x → ⟨ strands x ⟩) b

-- pure braids: a braid together with a labelling of its strands
BP : ℕ → Type
BP n = Σ[ x ∈ BB n ] (Fin (suc n) → ⟨ strands x ⟩)

pbase : ∀ {n} → BP n
pbase = base , λ k → k

P : ℕ → Type
P n = Path (BP n) pbase pbase

forget : ∀ {n} → P n → B n
forget = cong fst

-- P n is exactly the kernel of the permutation map
P≃ker : ∀ n → P n ≃ (Σ[ b ∈ B n ] (∀ k → perm {n} b k ≡ k))
P≃ker n = compEquiv (invEquiv ΣPath≃PathΣ) (Σ-cong-equiv-snd λ b →
  compEquiv (invEquiv funExtEquiv) (equivΠCod λ k → PathP≃Path _ _ _))

forget-inj : ∀ {n} (p q : P n) → forget p ≡ forget q → p ≡ q
forget-inj {n} p q h = isoFunInjective (equivToIso (P≃ker n)) _ _ (Σ≡Prop (λ b → isPropΠ λ k → isSetFin {suc n} (perm {n} b k) k) h)

isSetB : ∀ {n} → isSet (B n)
isSetB = trunc _ _

-- σᵢ² is pure
permGen : ∀ {n} (i : Fin n) k → perm {n} (gen i) k ≡ sw {n} i k
permGen {n} i k = uaβ (e {n} i) k

square-pure : ∀ {n} (i : Fin n) → P n
square-pure {n} i = invEq (P≃ker n) (gen i ∙ gen i , λ k →
  substComposite (λ x → ⟨ strands x ⟩) (gen i) (gen i) k
  ∙ cong (perm {n} (gen i)) (permGen {n} i k) ∙ permGen {n} i (sw {n} i k) ∙ sw² {n} i k)

-- computation: σ₀σ₁ on three strands sends strand 0 to position 2
test : perm {2} (gen fzero ∙ gen (fsuc fzero)) fzero ≡ fsuc (fsuc fzero)
test = refl
