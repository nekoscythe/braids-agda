{-
Short exact sequences of groups.
-}
module Braids.ShortExact where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Exact using (IsExact)
open import Cubical.Algebra.Group.Morphisms

-- The sequence 1 → N → G → Q → 1, with maps ι : N → G and π : G → Q, is short
-- exact.  The three conditions are the library's:
--   isInjective ι   if ι x = 1 then x = 1
--   IsExact ι π     each g in G is in the image of ι if and only if π g = 1
--   isSurjective π  each q in Q is in the image of π
record IsShortExact {N G Q : Group ℓ-zero} (ι : GroupHom N G) (π : GroupHom G Q) : Type where
  field
    injective     : isInjective ι
    image≡kernel  : IsExact ι π
    surjective    : isSurjective π
