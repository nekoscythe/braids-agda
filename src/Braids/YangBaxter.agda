{-
Braid gates from a solution of the Yang–Baxter equation.

A chain of sites, each with d levels (d = 2 for qubits).  A STATE on k sites
gives a number in the commutative ring R to every list of k levels:

    State k  =  Idx k → R,        Idx k  =  Fin d × (Fin d × ( ... × Unit))

so  φ (a , b , c , tt)  is the amplitude of the basis state |a b c⟩.  A MATRIX on
two sites is a d² × d² table: M a b a' b' is the entry in row |a b⟩ and column
|a' b'⟩.  It acts on the first two sites of a chain by

    (first M φ) (a , b , z)  =  Σ a' b'.  M a b a' b' · φ (a' , b' , z)

and  shift G  applies G to the sites after the first one.  The gate  gate M i
applies M to the sites i and i+1 and leaves the others alone.

    gate-linear      every gate is linear
    gates-commute    THEOREM A.  gates on disjoint sites commute, for every M
    gates-braid      THEOREM B.  if M satisfies the Yang–Baxter equation on three
                     sites, the gates satisfy the braid relation at every place
                     of every chain
    braidGates       THEOREM C.  so every braid on n+1 strands acts on n+1 sites:
                     a homomorphism from the braid group to the invertible maps
    braids-linear    every braid acts by a linear map
    columns          two linear maps that agree on basis states are equal; so the
                     Yang–Baxter equation is an equation of d³ × d³ matrices
    ChangeRing       a ring homomorphism carries all of this to another ring

COUNTING.  BraidGroup n has n generators, and its gates act on n+1 sites.

ORDER.  The Yang–Baxter equation is written with maps applied right to left,

    g₁ (g₂ (g₁ φ))  ≡  g₂ (g₁ (g₂ φ)),      g₁ = M on sites 0 1,  g₂ = M on sites 1 2,

which is the matrix equation  (M⊗1)(1⊗M)(M⊗1) = (1⊗M)(M⊗1)(1⊗M).

WHY IT SPREADS.  Nothing about a gate depends on the sites it does not touch: on
a long chain, the gates g₁ and g₂ act on three sites and carry the rest along.
So the equation on three sites gives the equation on sites 0 1 2 of any chain
(gates-braid, case fzero), and shifting moves it to sites i, i+1, i+2.
-}
module Braids.YangBaxter where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit ; tt)
open import Cubical.Data.SumFin using (Fin ; fzero ; fsuc)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.SymmetricGroup using (SymGroup)
open import Cubical.Relation.Nullary using (¬_ ; Dec ; yes ; no ; Discrete)
open import Cubical.Tactics.CommRingSolver

open import Braids.AdjacentSwaps
open import Braids.BraidGroup
open import Braids.Actions
open import Braids.Programs using (module Run)

module YangBaxter (R : CommRing ℓ-zero) (d : ℕ) where
  open CommRingStr (snd R)
  open RingTheory (CommRing→Ring R) using (0LeftAnnihilates ; 0RightAnnihilates)

  -- -------------------------------------------------------------------------
  -- Finite sums
  -- -------------------------------------------------------------------------

  ∑ : {k : ℕ} → (Fin k → ⟨ R ⟩) → ⟨ R ⟩
  ∑ {zero} f = 0r
  ∑ {suc k} f = f fzero + ∑ (λ a → f (fsuc a))

  ∑-cong : {k : ℕ} {f g : Fin k → ⟨ R ⟩} → (∀ a → f a ≡ g a) → ∑ f ≡ ∑ g
  ∑-cong h = cong ∑ (funExt h)

  private
    interchange : ∀ a b c e → (a + b) + (c + e) ≡ (a + c) + (b + e)
    interchange a b c e = solve! R

    swapScalar : ∀ m c x → m · (c · x) ≡ c · (m · x)
    swapScalar m c x = solve! R

  ∑-+ : {k : ℕ} (f g : Fin k → ⟨ R ⟩) → ∑ (λ a → f a + g a) ≡ ∑ f + ∑ g
  ∑-+ {zero} f g = sym (+IdR 0r)
  ∑-+ {suc k} f g = cong (f fzero + g fzero +_) (∑-+ (λ a → f (fsuc a)) (λ a → g (fsuc a)))
    ∙ interchange _ _ _ _

  ∑-· : {k : ℕ} (c : ⟨ R ⟩) (f : Fin k → ⟨ R ⟩) → c · ∑ f ≡ ∑ (λ a → c · f a)
  ∑-· {zero} c f = 0RightAnnihilates c
  ∑-· {suc k} c f = ·DistR+ _ _ _ ∙ cong (c · f fzero +_) (∑-· c (λ a → f (fsuc a)))

  ∑-0 : {k : ℕ} → ∑ {k} (λ _ → 0r) ≡ 0r
  ∑-0 {zero} = refl
  ∑-0 {suc k} = cong (0r +_) (∑-0 {k}) ∙ +IdR 0r

  -- δ a b is 1 when a = b and 0 otherwise.
  δ : {k : ℕ} → Fin k → Fin k → ⟨ R ⟩
  δ {suc k} fzero fzero = 1r
  δ {suc k} fzero (fsuc b) = 0r
  δ {suc k} (fsuc a) fzero = 0r
  δ {suc k} (fsuc a) (fsuc b) = δ a b

  ∑-δ : {k : ℕ} (a : Fin k) (f : Fin k → ⟨ R ⟩) → ∑ (λ b → δ a b · f b) ≡ f a
  ∑-δ {suc k} fzero f =
      cong (1r · f fzero +_) (∑-cong (λ b → 0LeftAnnihilates (f (fsuc b))) ∙ ∑-0 {k})
    ∙ +IdR _ ∙ ·IdL _
  ∑-δ {suc k} (fsuc a) f =
    cong₂ _+_ (0LeftAnnihilates _) (∑-δ a (λ b → f (fsuc b))) ∙ +IdL _

  -- -------------------------------------------------------------------------
  -- States
  -- -------------------------------------------------------------------------

  Idx : ℕ → Type
  Idx zero = Unit
  Idx (suc k) = Fin d × Idx k

  State : ℕ → Type
  State k = Idx k → ⟨ R ⟩

  isSetState : (k : ℕ) → isSet (State k)
  isSetState k = isSetΠ λ _ → is-set

  -- The sum over all basis states.
  ∑I : {k : ℕ} → State k → ⟨ R ⟩
  ∑I {zero} f = f tt
  ∑I {suc k} f = ∑ λ a → ∑I λ z → f (a , z)

  ∑I-cong : {k : ℕ} {f g : State k} → (∀ x → f x ≡ g x) → ∑I f ≡ ∑I g
  ∑I-cong h = cong ∑I (funExt h)

  ∑I-· : {k : ℕ} (c : ⟨ R ⟩) (f : State k) → c · ∑I f ≡ ∑I (λ x → c · f x)
  ∑I-· {zero} c f = refl
  ∑I-· {suc k} c f = ∑-· {d} c _ ∙ ∑-cong λ a → ∑I-· c (λ z → f (a , z))

  δI : {k : ℕ} → Idx k → Idx k → ⟨ R ⟩
  δI {zero} _ _ = 1r
  δI {suc k} (a , x) (b , y) = δ a b · δI x y

  -- The basis state |y⟩.
  ket : {k : ℕ} → Idx k → State k
  ket y x = δI x y

  ∑I-δ : {k : ℕ} (x : Idx k) (f : State k) → ∑I (λ y → δI x y · f y) ≡ f x
  ∑I-δ {zero} x f = ·IdL _
  ∑I-δ {suc k} (a , x) f =
      ∑-cong (λ b → ∑I-cong {k} (λ y → sym (·Assoc _ _ _)) ∙ sym (∑I-· {k} (δ a b) _))
    ∙ ∑-δ a (λ b → ∑I (λ y → δI x y · f (b , y)))
    ∙ ∑I-δ x (λ y → f (a , y))

  -- Every state is the sum of its amplitudes times basis states.
  expand : {k : ℕ} (φ : State k) → φ ≡ λ x → ∑I (λ y → φ y · ket y x)
  expand {k} φ = funExt λ x → sym (∑I-δ x φ) ∙ ∑I-cong {k} (λ y → ·Comm _ _)

  infixl 6 _⊕_
  infixr 7 _⊙_

  _⊕_ : {k : ℕ} → State k → State k → State k
  (φ ⊕ χ) x = φ x + χ x

  _⊙_ : {k : ℕ} → ⟨ R ⟩ → State k → State k
  (c ⊙ φ) x = c · φ x

  𝟘 : {k : ℕ} → State k
  𝟘 x = 0r

  -- -------------------------------------------------------------------------
  -- Linear maps
  -- -------------------------------------------------------------------------

  IsLinear : {k : ℕ} → (State k → State k) → Type
  IsLinear G = (∀ φ χ → G (φ ⊕ χ) ≡ G φ ⊕ G χ) × (∀ c φ → G (c ⊙ φ) ≡ c ⊙ G φ) × (G 𝟘 ≡ 𝟘)

  isPropIsLinear : {k : ℕ} (G : State k → State k) → isProp (IsLinear G)
  isPropIsLinear {k} G = isProp× (isPropΠ2 λ _ _ → isSetState k _ _)
    (isProp× (isPropΠ2 λ _ _ → isSetState k _ _) (isSetState k _ _))

  module _ {k : ℕ} {G : State k → State k} (l : IsLinear G) where
    lin-⊕ : ∀ φ χ → G (φ ⊕ χ) ≡ G φ ⊕ G χ
    lin-⊕ = fst l

    lin-⊙ : ∀ c φ → G (c ⊙ φ) ≡ c ⊙ G φ
    lin-⊙ = fst (snd l)

    lin-𝟘 : G 𝟘 ≡ 𝟘
    lin-𝟘 = snd (snd l)

    linear-∑ : {j : ℕ} (F : Fin j → State k)
      → G (λ x → ∑ λ a → F a x) ≡ λ x → ∑ λ a → G (F a) x
    linear-∑ {zero} F = lin-𝟘
    linear-∑ {suc j} F = lin-⊕ (F fzero) (λ x → ∑ λ a → F (fsuc a) x)
      ∙ cong (G (F fzero) ⊕_) (linear-∑ (λ a → F (fsuc a)))

    linear-∑· : {j : ℕ} (c : Fin j → ⟨ R ⟩) (F : Fin j → State k)
      → G (λ x → ∑ λ a → c a · F a x) ≡ λ x → ∑ λ a → c a · G (F a) x
    linear-∑· c F = linear-∑ (λ a → c a ⊙ F a)
      ∙ funExt λ x → ∑-cong λ a → cong (λ h → h x) (lin-⊙ (c a) (F a))

    linear-∑I : {m : ℕ} (F : Idx m → State k)
      → G (λ x → ∑I λ y → F y x) ≡ λ x → ∑I λ y → G (F y) x
    linear-∑I {zero} F = refl
    linear-∑I {suc m} F = linear-∑ (λ a x → ∑I λ z → F (a , z) x)
      ∙ funExt λ x → ∑-cong λ a → cong (λ h → h x) (linear-∑I (λ z → F (a , z)))

    linear-∑I· : {m : ℕ} (c : Idx m → ⟨ R ⟩) (F : Idx m → State k)
      → G (λ x → ∑I λ y → c y · F y x) ≡ λ x → ∑I λ y → c y · G (F y) x
    linear-∑I· c F = linear-∑I (λ y → c y ⊙ F y)
      ∙ funExt λ x → ∑I-cong λ y → cong (λ h → h x) (lin-⊙ (c y) (F y))

  linear-id : {k : ℕ} → IsLinear {k} (λ φ → φ)
  linear-id = (λ _ _ → refl) , (λ _ _ → refl) , refl

  linear-∘ : {k : ℕ} {G H : State k → State k} → IsLinear G → IsLinear H
    → IsLinear (λ φ → G (H φ))
  linear-∘ {G = G} lG lH =
      (λ φ χ → cong G (lin-⊕ lH φ χ) ∙ lin-⊕ lG _ _)
    , (λ c φ → cong G (lin-⊙ lH c φ) ∙ lin-⊙ lG _ _)
    , cong G (lin-𝟘 lH) ∙ lin-𝟘 lG

  scalar-linear : {k : ℕ} (c : ⟨ R ⟩) → IsLinear {k} (c ⊙_)
  scalar-linear c =
      (λ φ χ → funExt λ x → ·DistR+ _ _ _)
    , (λ c' φ → funExt λ x → swapScalar _ _ _)
    , funExt λ x → 0RightAnnihilates c

  -- THEOREM.  Two linear maps that agree on every basis state are equal.  The
  -- image of |y⟩ is column y of the matrix of the map, so this says that a
  -- linear map is determined by its matrix.
  columns : {k : ℕ} {G H : State k → State k} → IsLinear G → IsLinear H
    → (∀ y → G (ket y) ≡ H (ket y)) → ∀ φ → G φ ≡ H φ
  columns {G = G} {H} lG lH h φ =
      cong G (expand φ)
    ∙ linear-∑I· lG φ ket
    ∙ (λ i x → ∑I λ y → φ y · h y i x)
    ∙ sym (linear-∑I· lH φ ket)
    ∙ cong H (sym (expand φ))

  -- -------------------------------------------------------------------------
  -- Gates
  -- -------------------------------------------------------------------------

  Matrix : Type
  Matrix = Fin d → Fin d → Fin d → Fin d → ⟨ R ⟩

  -- M on the first two sites.
  first : {k : ℕ} → Matrix → State (suc (suc k)) → State (suc (suc k))
  first M φ (a , b , z) = ∑ λ a' → ∑ λ b' → M a b a' b' · φ (a' , b' , z)

  -- G on the sites after the first.
  shift : {k : ℕ} → (State k → State k) → State (suc k) → State (suc k)
  shift G φ (a , z) = G (λ z' → φ (a , z')) z

  -- M on the sites i and i+1 of n+1 sites.
  gate : Matrix → {n : ℕ} → Fin n → State (suc n) → State (suc n)
  gate M {suc n} fzero = first M
  gate M {suc n} (fsuc i) = shift (gate M i)

  first-linear : {k : ℕ} (M : Matrix) → IsLinear (first {k} M)
  first-linear M =
      (λ φ χ → funExt λ (a , b , z) →
        ∑-cong {d} (λ a' → ∑-cong {d} (λ b' → ·DistR+ _ _ _) ∙ ∑-+ {d} _ _) ∙ ∑-+ {d} _ _)
    , (λ c φ → funExt λ (a , b , z) →
        ∑-cong {d} (λ a' → ∑-cong {d} (λ b' → swapScalar _ _ _) ∙ sym (∑-· {d} c _)) ∙ sym (∑-· {d} c _))
    , funExt λ (a , b , z) →
        ∑-cong {d} (λ a' → ∑-cong {d} (λ b' → 0RightAnnihilates _) ∙ ∑-0 {d}) ∙ ∑-0 {d}

  shift-linear : {k : ℕ} {G : State k → State k} → IsLinear G → IsLinear (shift G)
  shift-linear l =
      (λ φ χ → funExt λ (a , z) → cong (λ h → h z) (lin-⊕ l (λ z' → φ (a , z')) (λ z' → χ (a , z'))))
    , (λ c φ → funExt λ (a , z) → cong (λ h → h z) (lin-⊙ l c (λ z' → φ (a , z'))))
    , funExt λ (a , z) → cong (λ h → h z) (lin-𝟘 l)

  -- THEOREM.  Every gate is linear.
  gate-linear : (M : Matrix) {n : ℕ} (i : Fin n) → IsLinear (gate M i)
  gate-linear M {suc n} fzero = first-linear M
  gate-linear M {suc n} (fsuc i) = shift-linear (gate-linear M i)

  -- THEOREM A.  Gates on disjoint sites commute: g_i g_j = g_j g_i when
  -- j ≥ i + 2.  (Far i j says exactly this.)  It holds for every matrix.
  gates-commute : (M : Matrix) {n : ℕ} (i j : Fin n) → Far i j
    → ∀ φ → gate M j (gate M i φ) ≡ gate M i (gate M j φ)
  gates-commute M {suc n} fzero fzero ()
  gates-commute M {suc (suc n)} fzero (fsuc fzero) ()
  gates-commute M {suc (suc n)} fzero (fsuc (fsuc j)) _ φ = funExt λ (a , b , z) →
      cong (λ h → h z) (linear-∑ l (λ a' z' → ∑ λ b' → M a b a' b' · φ (a' , b' , z')))
    ∙ ∑-cong {d} λ a' → cong (λ h → h z) (linear-∑· l (λ b' → M a b a' b') (λ b' z' → φ (a' , b' , z')))
    where
    l = gate-linear M j
  gates-commute M {suc n} (fsuc i) fzero ()
  gates-commute M {suc n} (fsuc i) (fsuc j) f φ = funExt λ (a , z) →
    cong (λ h → h z) (gates-commute M i j f (λ z' → φ (a , z')))

  -- The gates on three sites.
  g₁ g₂ : Matrix → State 3 → State 3
  g₁ M = gate M {2} fzero
  g₂ M = gate M {2} (fsuc fzero)

  -- (M⊗1)(1⊗M)(M⊗1) = (1⊗M)(M⊗1)(1⊗M), as maps on states of three sites.
  YangBaxterEquation : Matrix → Type
  YangBaxterEquation M = ∀ φ → g₁ M (g₂ M (g₁ M φ)) ≡ g₂ M (g₁ M (g₂ M φ))

  -- The same equation, column by column: an equation of d³ × d³ matrices.
  yangBaxter-columns : (M : Matrix)
    → (∀ y → g₁ M (g₂ M (g₁ M (ket y))) ≡ g₂ M (g₁ M (g₂ M (ket y))))
    → YangBaxterEquation M
  yangBaxter-columns M = columns
    (linear-∘ (gate-linear M fzero) (linear-∘ (gate-linear M (fsuc fzero)) (gate-linear M fzero)))
    (linear-∘ (gate-linear M (fsuc fzero)) (linear-∘ (gate-linear M fzero) (gate-linear M (fsuc fzero))))

  -- Sites 0 1 2 of a chain, with the other sites fixed at z.
  restrict₃ : {k : ℕ} → Idx k → State (suc (suc (suc k))) → State 3
  restrict₃ z φ (a , b , c , _) = φ (a , b , c , z)

  -- THEOREM B.  If M satisfies the Yang–Baxter equation on three sites, then
  -- g_i g_{i+1} g_i = g_{i+1} g_i g_{i+1} on n+1 sites, for every n and i.
  -- (Adj i j says j = i + 1.)
  gates-braid : (M : Matrix) → YangBaxterEquation M → {n : ℕ} (i j : Fin n) → Adj i j
    → ∀ φ → gate M i (gate M j (gate M i φ)) ≡ gate M j (gate M i (gate M j φ))
  gates-braid M yb {suc n} fzero fzero ()
  gates-braid M yb {suc (suc n)} fzero (fsuc fzero) _ φ = funExt λ (a , b , c , z) →
    cong (λ h → h (a , b , c , tt)) (yb (restrict₃ z φ))
  gates-braid M yb {suc (suc n)} fzero (fsuc (fsuc j)) ()
  gates-braid M yb {suc n} (fsuc i) fzero ()
  gates-braid M yb {suc n} (fsuc i) (fsuc j) a φ = funExt λ (x , z) →
    cong (λ h → h z) (gates-braid M yb i j a (λ z' → φ (x , z')))

  -- N undoes M on two sites: the matrix product M N is 1.
  Undoes : Matrix → Matrix → Type
  Undoes N M = ∀ φ → first {0} M (first N φ) ≡ φ

  undoes-columns : (N M : Matrix) → (∀ y → first {0} M (first N (ket y)) ≡ ket y) → Undoes N M
  undoes-columns N M = columns (linear-∘ (first-linear M) (first-linear N)) linear-id

  restrict₂ : {k : ℕ} → Idx k → State (suc (suc k)) → State 2
  restrict₂ z φ (a , b , _) = φ (a , b , z)

  -- If N undoes M on two sites, the gates of N undo the gates of M everywhere.
  gate-undoes : {N M : Matrix} → Undoes N M → {n : ℕ} (i : Fin n)
    → ∀ φ → gate M i (gate N i φ) ≡ φ
  gate-undoes u {suc n} fzero φ = funExt λ (a , b , z) →
    cong (λ h → h (a , b , tt)) (u (restrict₂ z φ))
  gate-undoes u {suc n} (fsuc i) φ = funExt λ (x , z) →
    cong (λ h → h z) (gate-undoes u i (λ z' → φ (x , z')))

  -- -------------------------------------------------------------------------
  -- Braids act on chains of sites
  -- -------------------------------------------------------------------------

  module BraidGates (M M⁻¹ : Matrix) (yb : YangBaxterEquation M)
    (right : Undoes M⁻¹ M) (left : Undoes M M⁻¹) where

    gateEquiv : {n : ℕ} → Fin n → State (suc n) ≃ State (suc n)
    gateEquiv i = isoToEquiv (iso (gate M i) (gate M⁻¹ i) (gate-undoes right i) (gate-undoes left i))

    private
      far : {n : ℕ} (i j : Fin n) → Far i j → ∀ φ → gate M j (gate M i φ) ≡ gate M i (gate M j φ)
      far = gates-commute M

      near : {n : ℕ} (i j : Fin n) → Adj i j → ∀ φ → gate M i (gate M j (gate M i φ)) ≡ gate M j (gate M i (gate M j φ))
      near = gates-braid M yb

    -- THEOREM C.  Every braid on n+1 strands acts on n+1 sites, and the
    -- generator σ i acts by the gate on the sites i and i+1.
    braidGates : (n : ℕ) → GroupHom (BraidGroup n) (SymGroup (State (suc n)) (isSetState (suc n)))
    braidGates n = braidAction (State (suc n) , isSetState (suc n)) gateEquiv far near

    braidGates-σ : {n : ℕ} (i : Fin n) → equivFun (fst (braidGates n) (σ i)) ≡ gate M i
    braidGates-σ i = cong equivFun (braidAction-σ (State _ , isSetState _) gateEquiv far near i)

    -- What a braid does to a state.
    act : {n : ℕ} → B n → State (suc n) → State (suc n)
    act {n} b = equivFun (fst (braidGates n) b)

    private
      act-step : {n : ℕ} (b : B n) (i : Fin n) → act (b ∙ σ i) ≡ λ φ → gate M i (act b φ)
      act-step {n} b i = cong {B = λ _ → State (suc n) → State (suc n)} equivFun (IsGroupHom.pres· (snd (braidGates n)) b (σ i))
        ∙ cong (λ (g : State (suc n) → State (suc n)) (φ : State (suc n)) → g (act b φ)) (braidGates-σ {n} i)

    -- THEOREM.  Every braid acts by a linear map.
    braids-linear : {n : ℕ} (b : B n) → IsLinear (act b)
    braids-linear {n} = braidInduction (λ b → IsLinear (act b)) (λ b → isPropIsLinear (act b))
      (subst IsLinear (sym (cong equivFun (IsGroupHom.pres1 (snd (braidGates n))))) linear-id)
      (λ i b l → subst IsLinear (sym (act-step b i)) (linear-∘ (gate-linear M i) l))
      (λ i b l → subst IsLinear (sym (back b i)) (linear-∘ (gate-linear M⁻¹ i) l))
      where
      back : (b : B n) (i : Fin n) → act b ≡ λ φ → gate M⁻¹ i (act (b ∙ σ i) φ)
      back b i = funExt λ φ → sym (gate-undoes left i (act b φ))
        ∙ cong (gate M⁻¹ i) (sym (funExt⁻ (act-step b i) φ))

    -- Braid programs run one gate at a time (Braids.Programs).
    module Running {n : ℕ} = Run {n} (State (suc n) , isSetState (suc n)) gateEquiv far near

  -- -------------------------------------------------------------------------
  -- Multiples of a matrix
  -- -------------------------------------------------------------------------

  scale : ⟨ R ⟩ → Matrix → Matrix
  scale c M a b a' b' = c · M a b a' b'

  transpose : Matrix → Matrix
  transpose M a b a' b' = M a' b' a b

  first-scale : {k : ℕ} (c : ⟨ R ⟩) (M : Matrix) (φ : State (suc (suc k)))
    → first (scale c M) φ ≡ c ⊙ first M φ
  first-scale c M φ = funExt λ (a , b , z) →
      ∑-cong {d} (λ a' → ∑-cong {d} (λ b' → sym (·Assoc _ _ _)) ∙ sym (∑-· {d} c _)) ∙ sym (∑-· {d} c _)

  gate-scale : (c : ⟨ R ⟩) (M : Matrix) {n : ℕ} (i : Fin n) (φ : State (suc n))
    → gate (scale c M) i φ ≡ c ⊙ gate M i φ
  gate-scale c M {suc n} fzero φ = first-scale c M φ
  gate-scale c M {suc n} (fsuc i) φ = funExt λ (a , z) →
    cong (λ h → h z) (gate-scale c M i (λ z' → φ (a , z')))

  -- THEOREM.  The Yang–Baxter equation is homogeneous: with M, every multiple
  -- of M satisfies it.
  scale-yangBaxter : (c : ⟨ R ⟩) (M : Matrix) → YangBaxterEquation M → YangBaxterEquation (scale c M)
  scale-yangBaxter c M yb φ =
    three fzero (fsuc fzero) ∙ cong (λ ψ → c ⊙ c ⊙ c ⊙ ψ) (yb φ) ∙ sym (three (fsuc fzero) fzero)
    where
    cM = scale c M

    three : (i j : Fin 2)
      → gate cM i (gate cM j (gate cM i φ)) ≡ c ⊙ c ⊙ c ⊙ gate M i (gate M j (gate M i φ))
    three i j =
        gate-scale c M i _
      ∙ cong (λ ψ → c ⊙ gate M i ψ) (gate-scale c M j _ ∙ cong (λ ψ → c ⊙ gate M j ψ) (gate-scale c M i φ))
      ∙ cong (c ⊙_) (lin-⊙ (gate-linear M i) c _
          ∙ cong (c ⊙_) (cong (gate M i) (lin-⊙ (gate-linear M j) c _) ∙ lin-⊙ (gate-linear M i) c _))

  -- -------------------------------------------------------------------------
  -- Checking by computation
  -- -------------------------------------------------------------------------

  private
    decideFin : {k : ℕ} (P : Fin k → Type) → (∀ a → Dec (P a)) → Dec (∀ a → P a)
    decideFin {zero} P dec = yes λ ()
    decideFin {suc k} P dec with dec fzero | decideFin (λ a → P (fsuc a)) (λ a → dec (fsuc a))
    ... | yes p | yes q = yes λ { fzero → p ; (fsuc a) → q a }
    ... | no ¬p | _ = no λ h → ¬p (h fzero)
    ... | yes _ | no ¬q = no λ h → ¬q (λ a → h (fsuc a))

  decideAll : {k : ℕ} (P : Idx k → Type) → (∀ x → Dec (P x)) → Dec (∀ x → P x)
  decideAll {zero} P dec with dec tt
  ... | yes p = yes λ _ → p
  ... | no ¬p = no λ h → ¬p (h tt)
  decideAll {suc k} P dec with decideFin (λ a → ∀ z → P (a , z)) (λ a → decideAll (λ z → P (a , z)) (λ z → dec (a , z)))
  ... | yes p = yes λ (a , z) → p a z
  ... | no ¬p = no λ h → ¬p (λ a z → h (a , z))

  -- Two states are equal when all their amplitudes are.
  sameState? : Discrete ⟨ R ⟩ → {k : ℕ} (φ χ : State k) → Dec (φ ≡ χ)
  sameState? disc φ χ with decideAll (λ x → φ x ≡ χ x) (λ x → disc (φ x) (χ x))
  ... | yes p = yes (funExt p)
  ... | no ¬p = no λ h → ¬p (funExt⁻ h)

  -- Two maps agree on every basis state, checked one column at a time.
  sameColumns? : Discrete ⟨ R ⟩ → {k : ℕ} (G H : State k → State k)
    → Dec (∀ y → G (ket y) ≡ H (ket y))
  sameColumns? disc G H = decideAll (λ y → G (ket y) ≡ H (ket y)) (λ y → sameState? disc _ _)

-- ---------------------------------------------------------------------------
-- Changing the ring
-- ---------------------------------------------------------------------------

-- A ring homomorphism f : R → S sends matrices and states over R to matrices and
-- states over S, and gates to gates.  So an equation between gates that holds on
-- basis states over R holds over S.  The main use is R = ℤ: equations checked
-- over ℤ by computation hold in every commutative ring.
module ChangeRing (R S : CommRing ℓ-zero) (d : ℕ) (f : CommRingHom R S) where
  private
    module ᴿ = YangBaxter R d
    module ˢ = YangBaxter S d
    module R = CommRingStr (snd R)
    module S = CommRingStr (snd S)
  open IsCommRingHom (snd f)

  mapS : {k : ℕ} → ᴿ.State k → ˢ.State k
  mapS φ x = fst f (φ x)

  mapM : ᴿ.Matrix → ˢ.Matrix
  mapM M a b a' b' = fst f (M a b a' b')

  map-∑ : {k : ℕ} (g : Fin k → ⟨ R ⟩) → fst f (ᴿ.∑ g) ≡ ˢ.∑ (λ a → fst f (g a))
  map-∑ {zero} g = pres0
  map-∑ {suc k} g = pres+ _ _ ∙ cong (fst f (g fzero) S.+_) (map-∑ (λ a → g (fsuc a)))

  map-first : {k : ℕ} (M : ᴿ.Matrix) (φ : ᴿ.State (suc (suc k)))
    → mapS (ᴿ.first M φ) ≡ ˢ.first (mapM M) (mapS φ)
  map-first M φ = funExt λ (a , b , z) →
    map-∑ {d} _ ∙ ˢ.∑-cong {d} λ a' → map-∑ {d} _ ∙ ˢ.∑-cong {d} λ b' → pres· _ _

  map-gate : (M : ᴿ.Matrix) {n : ℕ} (i : Fin n) (φ : ᴿ.State (suc n))
    → mapS (ᴿ.gate M i φ) ≡ ˢ.gate (mapM M) i (mapS φ)
  map-gate M {suc n} fzero φ = map-first M φ
  map-gate M {suc n} (fsuc i) φ = funExt λ (a , z) →
    cong (λ h → h z) (map-gate M i (λ z' → φ (a , z')))

  map-δ : {k : ℕ} (a b : Fin k) → fst f (ᴿ.δ a b) ≡ ˢ.δ a b
  map-δ {suc k} fzero fzero = pres1
  map-δ {suc k} fzero (fsuc b) = pres0
  map-δ {suc k} (fsuc a) fzero = pres0
  map-δ {suc k} (fsuc a) (fsuc b) = map-δ a b

  map-ket : {k : ℕ} (y : ᴿ.Idx k) → mapS (ᴿ.ket y) ≡ ˢ.ket y
  map-ket {k} y = funExt (go y)
    where
    go : {k : ℕ} (y x : ᴿ.Idx k) → fst f (ᴿ.δI x y) ≡ ˢ.δI x y
    go {zero} y x = pres1
    go {suc k} (b , y) (a , x) = pres· _ _ ∙ cong₂ S._·_ (map-δ a b) (go y x)

  -- THEOREM.  An equation between linear maps over S that come from maps over R
  -- holds if it holds on basis states over R.
  transfer : {k : ℕ} {G H : ᴿ.State k → ᴿ.State k} {G' H' : ˢ.State k → ˢ.State k}
    → ˢ.IsLinear G' → ˢ.IsLinear H'
    → (∀ φ → mapS (G φ) ≡ G' (mapS φ)) → (∀ φ → mapS (H φ) ≡ H' (mapS φ))
    → (∀ y → G (ᴿ.ket y) ≡ H (ᴿ.ket y)) → ∀ φ → G' φ ≡ H' φ
  transfer {G = G} {H} {G'} {H'} lG' lH' mG mH h = ˢ.columns lG' lH' λ y →
      cong G' (sym (map-ket y)) ∙ sym (mG (ᴿ.ket y)) ∙ cong mapS (h y)
    ∙ mH (ᴿ.ket y) ∙ cong H' (map-ket y)

  -- THEOREM.  The Yang–Baxter equation survives a change of ring.
  map-yangBaxter : (M : ᴿ.Matrix) → ᴿ.YangBaxterEquation M → ˢ.YangBaxterEquation (mapM M)
  map-yangBaxter M yb = transfer
    (ˢ.linear-∘ (ˢ.gate-linear M' fzero) (ˢ.linear-∘ (ˢ.gate-linear M' (fsuc fzero)) (ˢ.gate-linear M' fzero)))
    (ˢ.linear-∘ (ˢ.gate-linear M' (fsuc fzero)) (ˢ.linear-∘ (ˢ.gate-linear M' fzero) (ˢ.gate-linear M' (fsuc fzero))))
    (λ φ → map-gate M fzero _ ∙ cong (ˢ.g₁ M') (map-gate M (fsuc fzero) _ ∙ cong (ˢ.g₂ M') (map-gate M fzero φ)))
    (λ φ → map-gate M (fsuc fzero) _ ∙ cong (ˢ.g₂ M') (map-gate M fzero _ ∙ cong (ˢ.g₁ M') (map-gate M (fsuc fzero) φ)))
    (λ y → yb (ᴿ.ket y))
    where
    M' = mapM M
