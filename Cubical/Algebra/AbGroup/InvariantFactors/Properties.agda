{-

Existence and uniqueness of invariant factors:

- Isomorphic groups have the same invariant factors
  (invariantFactorsUnique)

- Every finitely presented abelian group has invariant factors
  (isFP→InvariantFactorsOf)

In particular, the type of invariant factors of an abelian group is a
proposition. This means that the invariant factors of a finitely
presented abelian group can be extracted from a proof of the mere
existence of a finite presentation.

-}
{-# OPTIONS --lossy-unification #-}
module Cubical.Algebra.AbGroup.InvariantFactors.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Divisibility
open import Cubical.Data.Int using (ℤ ; pos ; abs)
import Cubical.Data.Int.Divisibility as ℤ
open import Cubical.Data.Fin
open import Cubical.Data.List
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Relation.Nullary

open import Cubical.HITs.PropositionalTruncation as PT

open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.Int
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.AbGroup.Instances.Unit
open import Cubical.Algebra.AbGroup.FinitePresentation
open import Cubical.Algebra.AbGroup.FinitePresentation.Classification
open import Cubical.Algebra.IntegerMatrix.Smith.NormalForm
  using (isConsDivs) renaming (_∣all_ to _∣allℤ_)

open import Cubical.Algebra.AbGroup.InvariantFactors
open import Cubical.Algebra.AbGroup.InvariantFactors.Arithmetic

private
  variable
    ℓ ℓ' : Level

------------------------------------------------------------------------
-- Uniqueness

-- For n > 0 there are gcd(d₁ , n) · ... · gcd(dₖ , n) homomorphisms from
-- ℤ/d₁ × ... × ℤ/dₖ to ℤ/n
homCount : (ds : List ℕ) (m : ℕ)
  → AbGroupHom (⨁ℤ/ ds) (ℤAbGroup/ suc m) ≃ Fin (gcdProd (suc m) ds)
homCount [] m = isContr→Equiv (isContrAbGroupHomUnit _) isContrFin1
homCount (d ∷ ds) m =
  compEquiv (isoToEquiv (AbGroupHomDirProdIso _ _ _))
    (compEquiv (≃-× (compEquiv (isoToEquiv (AbGroupHomℤ/Iso _ d)) (ℤ/Torsion≃Fin d m))
                    (homCount ds m))
               factorEquiv)

invariantFactorsUnique : (ds es : List ℕ)
  → isInvariantFactors ds → isInvariantFactors es
  → AbGroupIso (⨁ℤ/ ds) (⨁ℤ/ es) → ds ≡ es
invariantFactorsUnique ds es ifds ifes e =
  gcdProd→≡ ds es
    (λ m → Fin-inj _ _ (ua
      (compEquiv (invEquiv (homCount ds m))
        (compEquiv (isoToEquiv (AbGroupHomPrecompIso _ e)) (homCount es m)))))
    ifds ifes

-- The invariant factors of a group
InvariantFactorsOf : AbGroup ℓ → Type ℓ
InvariantFactorsOf G = Σ[ ds ∈ List ℕ ] hasInvariantFactors G ds

isPropInvariantFactorsOf : (G : AbGroup ℓ) → isProp (InvariantFactorsOf G)
isPropInvariantFactorsOf G (ds , ifds , e) (es , ifes , e') =
  Σ≡Prop (isPropHasInvariantFactors G)
    (PT.rec2 (isOfHLevelList 0 isSetℕ _ _)
      (λ e e' → invariantFactorsUnique ds es ifds ifes
                  (compGroupIso (invGroupIso e) e'))
      e e')

hasInvariantFactorsIso : {G : AbGroup ℓ} {H : AbGroup ℓ'} (ds : List ℕ)
  → AbGroupIso G H → hasInvariantFactors G ds → hasInvariantFactors H ds
hasInvariantFactorsIso ds e (ifds , e') =
  ifds , PT.map (compGroupIso (invGroupIso e)) e'

------------------------------------------------------------------------
-- Existence for finitely presented groups

private
  -- Add an element to the list unless it is 1
  cons≢1 : (d : ℕ) → Dec (d ≡ 1) → List ℕ → List ℕ
  cons≢1 d (yes _) ds = ds
  cons≢1 d (no _) ds = d ∷ ds

  ∣all-cons≢1 : {n d : ℕ} (dec : Dec (d ≡ 1)) (ds : List ℕ)
    → n ∣ d → n ∣all ds → n ∣all cons≢1 d dec ds
  ∣all-cons≢1 (yes _) ds p q = q
  ∣all-cons≢1 (no _) ds p q = p , q

  isInvariantFactorsCons≢1 : (d : ℕ) (dec : Dec (d ≡ 1)) (ds : List ℕ)
    → d ∣all ds → isInvariantFactors ds → isInvariantFactors (cons≢1 d dec ds)
  isInvariantFactorsCons≢1 d (yes _) ds p q = q
  isInvariantFactorsCons≢1 d (no ¬p) ds p q = ¬p , p , q

  ℤ/1×Iso : (G : AbGroup₀) → AbGroupIso (dirProdAb (ℤAbGroup/ 1) G) G
  Iso.fun (fst (ℤ/1×Iso G)) = snd
  Iso.inv (fst (ℤ/1×Iso G)) g = 0 , g
  Iso.sec (fst (ℤ/1×Iso G)) _ = refl
  Iso.ret (fst (ℤ/1×Iso G)) _ = ΣPathP (isContr→isProp isContrFin1 _ _ , refl)
  snd (ℤ/1×Iso G) = makeIsGroupHom λ _ _ → refl

  cons≢1Iso : (d : ℕ) (dec : Dec (d ≡ 1)) (ds : List ℕ)
    → AbGroupIso (dirProdAb (ℤAbGroup/ d) (⨁ℤ/ ds)) (⨁ℤ/ (cons≢1 d dec ds))
  cons≢1Iso d (yes p) ds =
    subst (λ d → AbGroupIso (dirProdAb (ℤAbGroup/ d) (⨁ℤ/ ds)) (⨁ℤ/ ds))
          (sym p) (ℤ/1×Iso (⨁ℤ/ ds))
  cons≢1Iso d (no _) ds = idGroupIso

  -- Turn the diagonal of a Smith normal form into invariant factors:
  -- take absolute values, remove units and add a 0 for each free generator
  normalise : List ℤ → ℕ → List ℕ
  normalise [] zero = []
  normalise [] (suc n) = 0 ∷ normalise [] n
  normalise (x ∷ xs) n = cons≢1 (abs x) (discreteℕ (abs x) 1) (normalise xs n)

  ∣all-zeros : (d n : ℕ) → d ∣all normalise [] n
  ∣all-zeros d zero = tt
  ∣all-zeros d (suc n) = ∣-zeroʳ d , ∣all-zeros d n

  ∣all-normalise : (x : ℤ) (xs : List ℤ) (n : ℕ)
    → x ∣allℤ xs → abs x ∣all normalise xs n
  ∣all-normalise x [] n _ = ∣all-zeros (abs x) n
  ∣all-normalise x (y ∷ ys) n (p , q) =
    ∣all-cons≢1 _ _ (ℤ.∣→∣ℕ p) (∣all-normalise x ys n q)

  isInvariantFactorsNormalise : (xs : List ℤ) (n : ℕ)
    → isConsDivs xs → isInvariantFactors (normalise xs n)
  isInvariantFactorsNormalise [] zero _ = tt
  isInvariantFactorsNormalise [] (suc n) _ =
    znots , ∣all-zeros 0 n , isInvariantFactorsNormalise [] n tt
  isInvariantFactorsNormalise (x ∷ xs) n (p , q) =
    isInvariantFactorsCons≢1 _ _ _ (∣all-normalise x xs n p)
                             (isInvariantFactorsNormalise xs n q)

  normaliseIso : (xs : List ℤ) (n : ℕ)
    → AbGroupIso (FPGroupNormalForm' (pos n) xs) (⨁ℤ/ (normalise xs n))
  normaliseIso [] zero = idGroupIso
  normaliseIso [] (suc n) = GroupIsoDirProd idGroupIso (normaliseIso [] n)
  normaliseIso (x ∷ xs) n =
    compGroupIso (GroupIsoDirProd idGroupIso (normaliseIso xs n))
                 (cons≢1Iso (abs x) _ _)

isFP→InvariantFactorsOf : (G : AbGroup ℓ)
  → isFinitelyPresented G → InvariantFactorsOf G
isFP→InvariantFactorsOf G =
  PT.rec (isPropInvariantFactorsOf G) λ fp →
    let (xs , n , e) = isFP→isFPGroupNormalForm fp
    in normalise xs n
     , isInvariantFactorsNormalise xs n (isConsDivsNormalForm fp)
     , ∣ compGroupIso e (normaliseIso xs n) ∣₁

-- Any list of invariant factors of G agrees with a given one
InvariantFactorsOf≡ : (G : AbGroup ℓ) (ds : InvariantFactorsOf G) (es : List ℕ)
  → hasInvariantFactors G es → fst ds ≡ es
InvariantFactorsOf≡ G ds es h = cong fst (isPropInvariantFactorsOf G ds (es , h))

------------------------------------------------------------------------
-- The invariant factors of trivial and cyclic groups

AbGroupIsoUnit→hasInvariantFactors : (G : AbGroup ℓ)
  → AbGroupIso G (UnitAbGroup {ℓ = ℓ-zero}) → hasInvariantFactors G []
AbGroupIsoUnit→hasInvariantFactors G e = tt , ∣ e ∣₁

AbGroupIsoℤ/→hasInvariantFactors : (G : AbGroup ℓ) (d : ℕ) → ¬ d ≡ 1
  → AbGroupIso G (ℤAbGroup/ d) → hasInvariantFactors G (d ∷ [])
AbGroupIsoℤ/→hasInvariantFactors G d d≢1 e =
    (d≢1 , tt , tt)
  , ∣ compGroupIso e (invIso rUnit*×Iso , makeIsGroupHom λ _ _ → refl) ∣₁
