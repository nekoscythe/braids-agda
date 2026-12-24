{-
The Bell matrix: a braid gate that entangles.

Kauffman and Lomonaco ("Braiding operators are universal quantum gates", New
J. Phys. 6 (2004) 134, arXiv:quant-ph/0401090, Theorem 2) give this solution of
the Yang–Baxter equation on two qubits, in the basis |00⟩, |01⟩, |10⟩, |11⟩:

                 /  1   0   0   1 \
       1         |  0   1  -1   0 |
      ——  ·  B , |  0   1   1   0 |  =  B
      √2         \ -1   0   0   1 /

B sends the basis to the Bell states; for example  B |00⟩ = |00⟩ - |11⟩.

    bell-yangBaxter      B satisfies the Yang–Baxter equation over every
                         commutative ring (checked over ℤ by computation, then
                         carried along the map ℤ → R)
    bell-transpose       B Bᵀ = Bᵀ B = 2
    BellGates            where 2 has an inverse, B is invertible, and every braid
                         acts on n+1 qubits through B
    UnitaryBellGates     where 2 s² = 1, the matrix s B is orthogonal, satisfies
                         the Yang–Baxter equation, and gives the same braid action
                         up to scale; with s = 1/√2 this is the gate of the paper
    bell-entangles       B |00⟩ is not a product state (when 1 ≠ 0)
    swap-yangBaxter      the swap also satisfies the Yang–Baxter equation, for every
                         d, but it sends product states to product states

The Yang–Baxter equation is homogeneous, so B and B/√2 satisfy it together
(Braids.YangBaxter.scale-yangBaxter); the computation uses B and stays in ℤ.
-}
module Braids.BellMatrix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat using (ℕ ; suc ; snotz)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit ; tt)
open import Cubical.Data.Int using (ℤ ; pos ; negsuc ; discreteℤ ; injPos)
open import Cubical.Data.SumFin using (Fin ; fzero ; fsuc)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Fast.Int using (ℤCommRing ; module CanonicalHomFromℤ)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Tactics.CommRingSolver

open import Braids.MatrixLists using (fromYes)
open import Braids.YangBaxter

pattern q0 = fzero
pattern q1 = fsuc fzero

-- ---------------------------------------------------------------------------
-- Product states, and the swap
-- ---------------------------------------------------------------------------

module Products (R : CommRing ℓ-zero) (d : ℕ) where
  open CommRingStr (snd R)
  open YangBaxter R d

  -- The two-site state |u⟩ ⊗ |w⟩.
  _⊗_ : (Fin d → ⟨ R ⟩) → (Fin d → ⟨ R ⟩) → State 2
  (u ⊗ w) (a , b , _) = u a · w b

  IsProduct : State 2 → Type
  IsProduct v = Σ[ u ∈ (Fin d → ⟨ R ⟩) ] Σ[ w ∈ (Fin d → ⟨ R ⟩) ] v ≡ u ⊗ w

  -- |a b⟩ ↦ |b a⟩
  swap : Matrix
  swap a b a' b' = δ a b' · δ b a'

  private
    flip : {k : ℕ} → State (suc (suc k)) → State (suc (suc k))
    flip φ (a , b , z) = φ (b , a , z)

  first-swap : {k : ℕ} (φ : State (suc (suc k))) → first swap φ ≡ flip φ
  first-swap φ = funExt λ (a , b , z) →
      ∑-cong {d} (λ a' → ∑-cong {d} (λ b' → sym (·Assoc _ _ _)) ∙ ∑-δ a (λ b' → δ b a' · φ (a' , b' , z)))
    ∙ ∑-δ b (λ a' → φ (a' , a , z))

  private
    p : {k : ℕ} → first {k} swap ≡ flip
    p = funExt first-swap

  -- THEOREM.  The swap satisfies the Yang–Baxter equation.  Both sides reverse
  -- the three sites.
  swap-yangBaxter : YangBaxterEquation swap
  swap-yangBaxter φ =
      (λ i → p i (shift (p i) (p i φ)))
    ∙ (λ i → shift (p (~ i)) (p (~ i) (shift (p (~ i)) φ)))

  swap-undoes : Undoes swap swap
  swap-undoes φ = λ i → p i (p i φ)

  -- THEOREM.  The swap sends product states to product states.
  swap-product : (u w : Fin d → ⟨ R ⟩) → first swap (u ⊗ w) ≡ w ⊗ u
  swap-product u w = first-swap (u ⊗ w) ∙ funExt λ (a , b , _) → ·Comm _ _

  swap-keeps-products : ∀ v → IsProduct v → IsProduct (first swap v)
  swap-keeps-products v (u , w , h) = w , u , cong (first swap) h ∙ swap-product u w

-- On two qubits:  v is a product state only if  v₀₀ v₁₁ = v₀₁ v₁₀.
module Qubits (R : CommRing ℓ-zero) where
  open CommRingStr (snd R)
  open YangBaxter R 2
  open Products R 2

  private
    crossed : ∀ a₀ a₁ b₀ b₁ → (a₀ · b₀) · (a₁ · b₁) ≡ (a₀ · b₁) · (a₁ · b₀)
    crossed a₀ a₁ b₀ b₁ = solve! R

  -- THEOREM.
  product-criterion : (v : State 2) → IsProduct v
    → v (q0 , q0 , tt) · v (q1 , q1 , tt) ≡ v (q0 , q1 , tt) · v (q1 , q0 , tt)
  product-criterion v (u , w , h) =
      cong₂ _·_ (at (q0 , q0 , tt)) (at (q1 , q1 , tt))
    ∙ crossed (u q0) (u q1) (w q0) (w q1)
    ∙ sym (cong₂ _·_ (at (q0 , q1 , tt)) (at (q1 , q0 , tt)))
    where
    at = funExt⁻ h

-- ---------------------------------------------------------------------------
-- The Bell matrix over ℤ, by computation
-- ---------------------------------------------------------------------------

module ℤ₂ = YangBaxter ℤCommRing 2

-- Entry in row |a b⟩ and column |a' b'⟩.
bell : ℤ₂.Matrix
bell q0 q0 q0 q0 = pos 1
bell q0 q0 q1 q1 = pos 1
bell q0 q1 q0 q1 = pos 1
bell q0 q1 q1 q0 = negsuc 0
bell q1 q0 q0 q1 = pos 1
bell q1 q0 q1 q0 = pos 1
bell q1 q1 q0 q0 = negsuc 0
bell q1 q1 q1 q1 = pos 1
bell _ _ _ _ = pos 0

private
  ket00 ket11 : ℤ₂.State 2
  ket00 = ℤ₂.ket (q0 , q0 , tt)
  ket11 = ℤ₂.ket (q1 , q1 , tt)

-- B |00⟩ = |00⟩ - |11⟩
bell-|00⟩-ℤ : ℤ₂.first bell ket00 ≡ ket00 ℤ₂.⊕ negsuc 0 ℤ₂.⊙ ket11
bell-|00⟩-ℤ = fromYes (ℤ₂.sameState? discreteℤ _ _) refl

-- The two 8 × 8 matrices of the Yang–Baxter equation agree, column by column.
bell-yangBaxter-ℤ : ℤ₂.YangBaxterEquation bell
bell-yangBaxter-ℤ = ℤ₂.yangBaxter-columns bell
  (fromYes (ℤ₂.sameColumns? discreteℤ
    (λ φ → ℤ₂.g₁ bell (ℤ₂.g₂ bell (ℤ₂.g₁ bell φ))) (λ φ → ℤ₂.g₂ bell (ℤ₂.g₁ bell (ℤ₂.g₂ bell φ)))) refl)

bell-transpose-ℤ : ∀ y → ℤ₂.first bell (ℤ₂.first (ℤ₂.transpose bell) (ℤ₂.ket y)) ≡ pos 2 ℤ₂.⊙ ℤ₂.ket y
bell-transpose-ℤ = fromYes (ℤ₂.sameColumns? discreteℤ
  (λ (φ : ℤ₂.State 2) → ℤ₂.first bell (ℤ₂.first (ℤ₂.transpose bell) φ)) (pos 2 ℤ₂.⊙_)) refl

transpose-bell-ℤ : ∀ y → ℤ₂.first (ℤ₂.transpose bell) (ℤ₂.first bell (ℤ₂.ket y)) ≡ pos 2 ℤ₂.⊙ ℤ₂.ket y
transpose-bell-ℤ = fromYes (ℤ₂.sameColumns? discreteℤ
  (λ (φ : ℤ₂.State 2) → ℤ₂.first (ℤ₂.transpose bell) (ℤ₂.first bell φ)) (pos 2 ℤ₂.⊙_)) refl

-- ---------------------------------------------------------------------------
-- The Bell matrix over any commutative ring
-- ---------------------------------------------------------------------------

module Bell (S : CommRing ℓ-zero) where
  open CommRingStr (snd S)
  open YangBaxter S 2
  open Products S 2
  open Qubits S
  open CanonicalHomFromℤ S using (fromℤHom)
  open ChangeRing ℤCommRing S 2 fromℤHom

  private
    two·_ : ∀ {k} → ℤ₂.State k → Type
    two· φ = mapS (pos 2 ℤ₂.⊙ φ) ≡ (1r + 1r) ⊙ mapS φ

    map-two : ∀ {k} (φ : ℤ₂.State k) → two· φ
    map-two φ = funExt λ x → IsCommRingHom.pres· (snd fromℤHom) (pos 2) (φ x)

  B : Matrix
  B = mapM bell

  -- THEOREM.  The Bell matrix satisfies the Yang–Baxter equation.
  bell-yangBaxter : YangBaxterEquation B
  bell-yangBaxter = map-yangBaxter bell bell-yangBaxter-ℤ

  -- THEOREM.  B Bᵀ = 2 and Bᵀ B = 2.
  bell-transpose : ∀ φ → first B (first (transpose B) φ) ≡ (1r + 1r) ⊙ φ
  bell-transpose = transfer
    {G = λ φ → ℤ₂.first bell (ℤ₂.first (ℤ₂.transpose bell) φ)} {H = pos 2 ℤ₂.⊙_}
    (linear-∘ (first-linear B) (first-linear (transpose B))) (scalar-linear (1r + 1r))
    (λ φ → map-first bell (ℤ₂.first (ℤ₂.transpose bell) φ) ∙ cong (first B) (map-first (ℤ₂.transpose bell) φ))
    map-two bell-transpose-ℤ

  transpose-bell : ∀ φ → first (transpose B) (first B φ) ≡ (1r + 1r) ⊙ φ
  transpose-bell = transfer
    {G = λ φ → ℤ₂.first (ℤ₂.transpose bell) (ℤ₂.first bell φ)} {H = pos 2 ℤ₂.⊙_}
    (linear-∘ (first-linear (transpose B)) (first-linear B)) (scalar-linear (1r + 1r))
    (λ φ → map-first (ℤ₂.transpose bell) (ℤ₂.first bell φ) ∙ cong (first (transpose B)) (map-first bell φ))
    map-two transpose-bell-ℤ

  -- THEOREM.  B entangles: B |00⟩ = |00⟩ - |11⟩ is not a product state.
  bell-entangles : ¬ (1r ≡ 0r) → ¬ IsProduct (first B (ket (q0 , q0 , tt)))
  bell-entangles 1≢0 prod = 1≢0 (one≡zero (product-criterion _ prod'))
    where
    v : State 2
    v = mapS (ℤ₂.first bell ket00)

    is-v : first B (ket (q0 , q0 , tt)) ≡ v
    is-v = cong (first B) (sym (map-ket (q0 , q0 , tt))) ∙ sym (map-first bell ket00)

    prod' : IsProduct v
    prod' = subst IsProduct is-v prod

    one≡zero : 1r · (- 1r) ≡ 0r · 0r → 1r ≡ 0r
    one≡zero h = left ∙ cong -_ h ∙ right
      where
      left : 1r ≡ - (1r · (- 1r))
      left = solve! S
      right : - (0r · 0r) ≡ 0r
      right = solve! S

  -- Where 2 has an inverse h, the inverse of B is h Bᵀ.
  module BellGates (h : ⟨ S ⟩) (half : h + h ≡ 1r) where
    B⁻¹ : Matrix
    B⁻¹ = scale h (transpose B)

    private
      halve : ∀ x → h · ((1r + 1r) · x) ≡ x
      halve x = lemma ∙ cong (_· x) half ∙ ·IdL x
        where
        lemma : h · ((1r + 1r) · x) ≡ (h + h) · x
        lemma = solve! S

    right : Undoes B⁻¹ B
    right φ = cong (first B) (first-scale h (transpose B) φ)
      ∙ lin-⊙ (first-linear B) h (first (transpose B) φ) ∙ cong (h ⊙_) (bell-transpose φ) ∙ funExt λ x → halve (φ x)

    left : Undoes B B⁻¹
    left φ = first-scale h (transpose B) (first B φ)
      ∙ cong (h ⊙_) (transpose-bell φ) ∙ funExt λ x → halve (φ x)

    -- THEOREM.  Every braid on n+1 strands acts on n+1 qubits, with σ i acting
    -- by B on the qubits i and i+1 (braidGates, braidGates-σ, braids-linear).
    open BraidGates B B⁻¹ bell-yangBaxter right left public

  -- Where 2 s² = 1 (for example s = 1/√2 in ℝ or ℂ), the matrix U = s B is
  -- orthogonal: its inverse is its transpose.  Its entries are real, so over ℂ
  -- it is unitary.
  module UnitaryBellGates (s : ⟨ S ⟩) (norm : s · s + s · s ≡ 1r) where
    U : Matrix
    U = scale s B

    private
      halve : ∀ x → s · (s · ((1r + 1r) · x)) ≡ x
      halve x = lemma ∙ cong (_· x) norm ∙ ·IdL x
        where
        lemma : s · (s · ((1r + 1r) · x)) ≡ (s · s + s · s) · x
        lemma = solve! S

    unitary-yangBaxter : YangBaxterEquation U
    unitary-yangBaxter = scale-yangBaxter s B bell-yangBaxter

    right : Undoes (transpose U) U
    right φ = first-scale s B (first (transpose U) φ)
      ∙ cong (s ⊙_) (cong (first B) (first-scale s (transpose B) φ)
        ∙ lin-⊙ (first-linear B) s (first (transpose B) φ) ∙ cong (s ⊙_) (bell-transpose φ))
      ∙ funExt λ x → halve (φ x)

    left : Undoes U (transpose U)
    left φ = first-scale s (transpose B) (first U φ)
      ∙ cong (s ⊙_) (cong (first (transpose B)) (first-scale s B φ)
        ∙ lin-⊙ (first-linear (transpose B)) s (first B φ) ∙ cong (s ⊙_) (transpose-bell φ))
      ∙ funExt λ x → halve (φ x)

    -- THEOREM.  Every braid acts on n+1 qubits by orthogonal gates U.
    open BraidGates U (transpose U) unitary-yangBaxter right left public

-- In ℤ, 1 ≠ 0, so the Bell matrix entangles there.
bell-entangles-ℤ : ¬ Products.IsProduct ℤCommRing 2 (ℤ₂.first (Bell.B ℤCommRing) (ℤ₂.ket (q0 , q0 , tt)))
bell-entangles-ℤ = Bell.bell-entangles ℤCommRing λ p → snotz (injPos p)
