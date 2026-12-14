{-

Invariant factors of abelian groups.

A list of natural numbers d₁ , ... , dₖ is a list of invariant factors
if no dᵢ is 1 and d₁ ∣ d₂ ∣ ... ∣ dₖ. It represents the group

  ℤ/d₁ × ... × ℤ/dₖ

where ℤ/0 = ℤ. In particular, the rank of the group is the number of
zeros in the list (which are necessarily at the end).

-}
module Cubical.Algebra.AbGroup.InvariantFactors where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Divisibility
open import Cubical.Data.List
open import Cubical.Data.Unit
open import Cubical.Data.Sigma

open import Cubical.Relation.Nullary

open import Cubical.HITs.PropositionalTruncation

open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Unit
open import Cubical.Algebra.AbGroup.Instances.IntMod

private
  variable
    ℓ : Level

-- n divides all elements of the list
_∣all_ : ℕ → List ℕ → Type
n ∣all [] = Unit
n ∣all (d ∷ ds) = (n ∣ d) × (n ∣all ds)

isProp∣all : (n : ℕ) (ds : List ℕ) → isProp (n ∣all ds)
isProp∣all n [] = isPropUnit
isProp∣all n (d ∷ ds) = isProp× isProp∣ (isProp∣all n ds)

∣all-trans : {m n : ℕ} (ds : List ℕ) → m ∣ n → n ∣all ds → m ∣all ds
∣all-trans [] p _ = tt
∣all-trans (d ∷ ds) p (q , r) = ∣-trans p q , ∣all-trans ds p r

isInvariantFactors : List ℕ → Type
isInvariantFactors [] = Unit
isInvariantFactors (d ∷ ds) = (¬ d ≡ 1) × (d ∣all ds) × isInvariantFactors ds

isPropIsInvariantFactors : (ds : List ℕ) → isProp (isInvariantFactors ds)
isPropIsInvariantFactors [] = isPropUnit
isPropIsInvariantFactors (d ∷ ds) =
  isProp× (isProp¬ _) (isProp× (isProp∣all d ds) (isPropIsInvariantFactors ds))

InvariantFactors : Type
InvariantFactors = Σ[ ds ∈ List ℕ ] isInvariantFactors ds

-- The group ℤ/d₁ × ... × ℤ/dₖ
⨁ℤ/ : List ℕ → AbGroup₀
⨁ℤ/ [] = UnitAbGroup
⨁ℤ/ (d ∷ ds) = dirProdAb (ℤAbGroup/ d) (⨁ℤ/ ds)

-- G has invariant factors ds
hasInvariantFactors : AbGroup ℓ → List ℕ → Type ℓ
hasInvariantFactors G ds = isInvariantFactors ds × ∥ AbGroupIso G (⨁ℤ/ ds) ∥₁

isPropHasInvariantFactors : (G : AbGroup ℓ) (ds : List ℕ)
  → isProp (hasInvariantFactors G ds)
isPropHasInvariantFactors G ds = isProp× (isPropIsInvariantFactors ds) squash₁
