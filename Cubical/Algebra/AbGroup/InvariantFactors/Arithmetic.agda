{-

The arithmetic part of the uniqueness of invariant factors: a list of
invariant factors d₁ , ... , dₖ is determined by the function

  n ↦ gcd(d₁ , n) · ... · gcd(dₖ , n)

for n > 0. This function counts the homomorphisms from
ℤ/d₁ × ... × ℤ/dₖ to ℤ/n.

-}
module Cubical.Algebra.AbGroup.InvariantFactors.Arithmetic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Divisibility
open import Cubical.Data.Nat.GCD
open import Cubical.Data.List
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sum
open import Cubical.Data.Sigma

open import Cubical.Relation.Nullary

open import Cubical.Algebra.AbGroup.InvariantFactors

gcdProd : ℕ → List ℕ → ℕ
gcdProd n [] = 1
gcdProd n (d ∷ ds) = gcd d n · gcdProd n ds

private
  -- Some arithmetic lemmas
  <-·ʳ-pos : {a b c : ℕ} → a < b → 0 < c → a · c < b · c
  <-·ʳ-pos {c = zero} p q = ⊥.rec (¬-<-zero q)
  <-·ʳ-pos {c = suc c} p q = <-·ʳ p

  inj-nz· : {a b c : ℕ} → ¬ a ≡ 0 → a · b ≡ a · c → b ≡ c
  inj-nz· {a = zero} p q = ⊥.rec (p refl)
  inj-nz· {a = suc a} p q = inj-sm· {m = a} q

  ^-cancel-≤ : (b k l : ℕ) → suc (suc b) ^ k ≤ suc (suc b) ^ l → k ≤ l
  ^-cancel-≤ b k l p with splitℕ-≤ k l
  ... | inl q = q
  ... | inr q = ⊥.rec (<-asym (<-^ˡ {k = b} q) p)

  -- If a and b have the same positive divisors then they are equal
  sameDivisors→≡ : (a b : ℕ)
    → ((m : ℕ) → suc m ∣ a → suc m ∣ b)
    → ((m : ℕ) → suc m ∣ b → suc m ∣ a)
    → a ≡ b
  sameDivisors→≡ zero zero f g = refl
  sameDivisors→≡ zero (suc b) f g =
    ⊥.rec (<-irrefl (m∣sn→m≤sn (f (suc b) (∣-zeroʳ _))))
  sameDivisors→≡ (suc a) zero f g =
    ⊥.rec (<-irrefl (m∣sn→m≤sn (g (suc a) (∣-zeroʳ _))))
  sameDivisors→≡ (suc a) (suc b) f g =
    antisym∣ (f a (∣-refl refl)) (g b (∣-refl refl))

  -- Any d ≠ 1 has a divisor ≥ 2
  divisor≥2 : (d : ℕ) → ¬ d ≡ 1 → Σ[ b ∈ ℕ ] suc (suc b) ∣ d
  divisor≥2 zero p = 0 , ∣-zeroʳ _
  divisor≥2 (suc zero) p = ⊥.rec (p refl)
  divisor≥2 (suc (suc b)) p = b , ∣-refl refl

-- Basic properties of gcdProd
gcd≤ : (d m : ℕ) → gcd d (suc m) ≤ suc m
gcd≤ d m = m∣sn→m≤sn (gcd[m,n]∣n d (suc m))

gcdProd≤ : (m : ℕ) (ds : List ℕ) → gcdProd (suc m) ds ≤ suc m ^ length ds
gcdProd≤ m [] = ≤-refl
gcdProd≤ m (d ∷ ds) =
  ≤-trans (≤-·ʳ (gcd≤ d m)) (≤-·ˡ {k = suc m} (gcdProd≤ m ds))

∣all→gcdProd : (n : ℕ) (ds : List ℕ) → n ∣all ds → gcdProd n ds ≡ n ^ length ds
∣all→gcdProd n [] _ = refl
∣all→gcdProd n (d ∷ ds) (p , q) =
  cong₂ _·_ (isGCD→gcd≡ (symGCD (divsGCD p))) (∣all→gcdProd n ds q)

-- If gcdProd n ds is as large as possible, then n divides the first
-- element of ds
gcdProd→∣ : (m d : ℕ) (ds : List ℕ)
  → gcdProd (suc m) (d ∷ ds) ≡ suc m ^ suc (length ds) → suc m ∣ d
gcdProd→∣ m d ds p with ≤-split (gcd≤ d m)
... | inl q = ⊥.rec (<→≢ (≤<-trans (≤-·ˡ {k = gcd d (suc m)} (gcdProd≤ m ds))
                                    (<-·ʳ-pos q (0<^ {m} (length ds)))) p)
... | inr q = subst (_∣ d) q (gcd[m,n]∣m d (suc m))

module _ (ds es : List ℕ)
  (p : (m : ℕ) → gcdProd (suc m) ds ≡ gcdProd (suc m) es) where

  private
    length≤ : (ds es : List ℕ) → isInvariantFactors ds
      → ((m : ℕ) → gcdProd (suc m) ds ≡ gcdProd (suc m) es)
      → length ds ≤ length es
    length≤ [] es _ _ = zero-≤
    length≤ (d ∷ ds) es (d≢1 , d∣ds , _) p =
      let (b , q) = divisor≥2 d d≢1
          n = suc (suc b)
      in ^-cancel-≤ b _ _
           (subst (_≤ n ^ length es)
                  (sym (p (suc b))
                  ∙ ∣all→gcdProd n (d ∷ ds) (q , ∣all-trans ds q d∣ds))
                  (gcdProd≤ (suc b) es))

    main : (ds es : List ℕ) → length ds ≡ length es
      → isInvariantFactors ds → isInvariantFactors es
      → ((m : ℕ) → gcdProd (suc m) ds ≡ gcdProd (suc m) es)
      → ds ≡ es
    main [] [] _ _ _ _ = refl
    main [] (e ∷ es) l _ _ _ = ⊥.rec (znots l)
    main (d ∷ ds) [] l _ _ _ = ⊥.rec (snotz l)
    main (d ∷ ds) (e ∷ es) l (_ , d∣ds , ifds) (_ , e∣es , ifes) p =
      cong₂ _∷_ d≡e (main ds es (injSuc l) ifds ifes p')
      where
      d≡e : d ≡ e
      d≡e = sameDivisors→≡ d e
        (λ m q → gcdProd→∣ m e es
          (sym (p m) ∙ ∣all→gcdProd (suc m) (d ∷ ds) (q , ∣all-trans ds q d∣ds)
                     ∙ cong (λ k → suc m ^ suc k) (injSuc l)))
        (λ m q → gcdProd→∣ m d ds
          (p m ∙ ∣all→gcdProd (suc m) (e ∷ es) (q , ∣all-trans es q e∣es)
               ∙ cong (λ k → suc m ^ suc k) (sym (injSuc l))))

      p' : (m : ℕ) → gcdProd (suc m) ds ≡ gcdProd (suc m) es
      p' m = inj-nz· (¬gcdSuc≡0 d m)
               (p m ∙ cong (λ x → gcd x (suc m) · gcdProd (suc m) es) (sym d≡e))

  gcdProd→≡ : isInvariantFactors ds → isInvariantFactors es → ds ≡ es
  gcdProd→≡ ifds ifes =
    main ds es (≤-antisym (length≤ ds es ifds p) (length≤ es ds ifes (sym ∘ p)))
         ifds ifes p
