{-
Prop. 3.38 of Braids.SatiSchreiber for K = 12, with 12 by 12 matrices.

This takes about a minute, so the main build does not check it.  To check it:

    agda src/Braids/SatiSchreiber12.agda
-}
module Braids.SatiSchreiber12 where

open import Cubical.Foundations.Prelude
open import Braids.Cyclotomic
open import Braids.MatrixLists
open import Braids.SatiSchreiber

torus-12 : Torus.Claims 12 1 (√3 + √3)
torus-12 = fromYes (Torus.claims? 12 1 (√3 + √3)) refl
