{-# OPTIONS --lossy-unification #-}
module Cubical.Algebra.AbGroup.Instances.IntMod where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function

open import Cubical.Algebra.AbGroup

open import Cubical.Algebra.Group.Instances.Int
open import Cubical.Algebra.AbGroup.Instances.Int
open import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.ZAction

open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Nat renaming (_+_ to _+ℕ_ ; _·_ to _·ℕ_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive
open import Cubical.Data.Nat.Mod
open import Cubical.Data.Nat.Divisibility
open import Cubical.Data.Nat.GCD
open import Cubical.Data.Int
  renaming (_+_ to _+ℤ_ ; _·_ to _·ℤ_ ; -_ to -ℤ_)
open import Cubical.Data.Fin
open import Cubical.Data.Fin.Arithmetic
open import Cubical.Data.Sigma
open import Cubical.Data.Sum

open import Cubical.Relation.Nullary

open import Cubical.HITs.SetQuotients as SQ
open import Cubical.HITs.PropositionalTruncation as PT

ℤAbGroup/_ : ℕ → AbGroup ℓ-zero
ℤAbGroup/ n = Group→AbGroup (ℤGroup/ n) (comm n)
  where
  comm : (n : ℕ) (x y : fst (ℤGroup/ n))
   → GroupStr._·_ (snd (ℤGroup/ n)) x y
    ≡ GroupStr._·_ (snd (ℤGroup/ n)) y x
  comm zero = +Comm
  comm (suc n) = +ₘ-comm

ℤ/2 : AbGroup ℓ-zero
ℤ/2 = ℤAbGroup/ 2

ℤ/2[2]≅ℤ/2 : AbGroupIso (ℤ/2 [ 2 ]ₜ) ℤ/2
Iso.fun (fst ℤ/2[2]≅ℤ/2) = fst
Iso.inv (fst ℤ/2[2]≅ℤ/2) x = x , cong (x +ₘ_) (+ₘ-rUnit x) ∙ x+x x
  where
  x+x : (x : ℤ/2 .fst) → x +ₘ x ≡ fzero
  x+x = ℤ/2-elim refl refl
Iso.sec (fst ℤ/2[2]≅ℤ/2) x = Σ≡Prop (λ z → isProp<ᵗ {z} {m = 2}) refl
Iso.ret (fst ℤ/2[2]≅ℤ/2) x = Σ≡Prop (λ _ → isSetFin {k = 2} _ _) refl
snd ℤ/2[2]≅ℤ/2 = makeIsGroupHom λ _ _ → refl

ℤ/2/2≅ℤ/2 : AbGroupIso (ℤ/2 /^ 2) ℤ/2
Iso.fun (fst ℤ/2/2≅ℤ/2) =
  SQ.rec (isSetFin {k = 2}) (λ x → x) lem
  where
  lem : _
  lem = ℤ/2-elim (ℤ/2-elim (λ _ → refl)
        (PT.rec (isSetFin {k = 2}  _ _)
          (uncurry (ℤ/2-elim
          (λ p → ⊥.rec (snotz (sym (cong fst p))))
           λ p → ⊥.rec (snotz (sym (cong fst p)))))))
        (ℤ/2-elim (PT.rec (isSetFin {k = 2}  _ _)
          (uncurry (ℤ/2-elim
          (λ p → ⊥.rec (snotz (sym (cong fst p))))
           λ p → ⊥.rec (snotz (sym (cong fst p))))))
          λ _ → refl)
Iso.inv (fst ℤ/2/2≅ℤ/2) = [_]
Iso.sec (fst ℤ/2/2≅ℤ/2) _ = refl
Iso.ret (fst ℤ/2/2≅ℤ/2) =
  SQ.elimProp (λ _ → squash/ _ _) λ _ → refl
snd ℤ/2/2≅ℤ/2 = makeIsGroupHom
  (SQ.elimProp (λ _ → isPropΠ λ _ → isSetFin {k = 2} _ _)
  λ a → SQ.elimProp (λ _ → isSetFin {k = 2} _ _) λ b → refl)

ℤTorsion : (n : ℕ) → isContr (fst (ℤAbGroup [ (suc n) ]ₜ))
fst (ℤTorsion n) = AbGroupStr.0g (snd (ℤAbGroup [ (suc n) ]ₜ))
snd (ℤTorsion n) (a , p) = Σ≡Prop (λ _ → isSetℤ _ _)
  (sym (help a (ℤ·≡· (pos (suc n)) a ∙ p)))
  where
  help : (a : ℤ) → a +ℤ pos n ·ℤ a ≡ 0 → a ≡ 0
  help (pos zero) p = refl
  help (pos (suc a)) p =
    ⊥.rec (snotz (injPos (pos+ (suc a) (n ·ℕ suc a)
                 ∙ cong (pos (suc a) +ℤ_) (pos·pos n (suc a)) ∙ p)))
  help (negsuc a) p = ⊥.rec
    (snotz (injPos (cong -ℤ_ (negsuc+ a (n ·ℕ suc a)
                 ∙ (cong (negsuc a +ℤ_)
                     (cong (-ℤ_) (pos·pos n (suc a)))
                 ∙ sym (cong (negsuc a +ℤ_) (pos·negsuc n a)) ∙ p)))))

-- ℤ/k can also be defined as the quotient ℤ/im(k·_).
-- Below we show that the two definitions agree.
-- Definition of ℤ/im(n·_)
ℤAbGroup/' : ℤ → AbGroup ℓ-zero
ℤAbGroup/' x = ℤAbGroup /Im multₗHom ℤAbGroup x

-- n mod k for n an integer
_modℤ_ : (n : ℤ) (k : ℕ) → Fin (suc k)
pos n modℤ k = n mod (suc k) , <→<ᵗ (mod< k n)
negsuc n modℤ k = -ₘ (pos (suc n) modℤ k)

-- ℤ → ℤ/k
ℤ→ℤAbGroup/ : (k : ℕ) → ℤ → fst (ℤAbGroup/ k)
ℤ→ℤAbGroup/ zero x = x
ℤ→ℤAbGroup/ (suc k) x = x modℤ k

-- A bunch of basic properties of ℤ→ℤAbGroup/ (culminating in
-- a proof that it is a group homomorphism)
module ℤ→ℤAbGroup/Lemmas where
  ℤ→ℤAbGroup/Vanish-pos : (x : ℕ) (y : ℤ)
    → ℤ→ℤAbGroup/ x (pos x ·ℤ y) ≡ GroupStr.1g (snd (ℤGroup/ x))
  ℤ→ℤAbGroup/Vanish-pos zero y = refl
  ℤ→ℤAbGroup/Vanish-pos (suc n) (pos k) =
    cong (_modℤ n) (sym (pos·pos (suc n) k) ∙ cong pos (·-comm (suc n) k))
    ∙ Σ≡Prop (λ _ → isProp<ᵗ) (zero-charac-gen (suc n) k)
  ℤ→ℤAbGroup/Vanish-pos (suc n) (negsuc r) =
    cong (_modℤ n) (pos·negsuc (suc n) r
                   ∙ sym (cong -ℤ_ (pos·pos (suc n) (suc r))))
    ∙ cong (-ₘ_ {n = n}) (Σ≡Prop (λ _ → isProp<ᵗ)
         {u = pos (suc n ·ℕ suc r) modℤ n} {v = fzero}
         (cong (_mod (suc n)) (·-comm (suc n) (suc r))
         ∙ zero-charac-gen (suc n) (suc r)))
    ∙ -ₘ-fzero n

  ℤ→ℤAbGroup/Vanish : (x y : ℤ)
    → ℤ→ℤAbGroup/ (abs x) (x ·ℤ y) ≡ GroupStr.1g (snd (ℤGroup/ abs x))
  ℤ→ℤAbGroup/Vanish (pos n) y = ℤ→ℤAbGroup/Vanish-pos n y
  ℤ→ℤAbGroup/Vanish (negsuc n) (pos k) =
     cong (_modℤ n) (negsuc·pos n k ∙ -DistR· (pos (suc n)) (pos k))
    ∙ ℤ→ℤAbGroup/Vanish-pos (suc n) (-ℤ (pos k))
  ℤ→ℤAbGroup/Vanish (negsuc n) (negsuc r) =
    cong (_modℤ n) (negsuc·negsuc n r)
    ∙ ℤ→ℤAbGroup/Vanish-pos (suc n) (pos (suc r))

  ℤ→ℤAbGroup/-ₘ : (k : ℕ) (x : ℤ)
    → ℤ→ℤAbGroup/ (suc k) (-ℤ x) ≡ -ₘ ℤ→ℤAbGroup/ (suc k) x
  ℤ→ℤAbGroup/-ₘ k (pos zero) = sym (-ₘ-fzero k)
  ℤ→ℤAbGroup/-ₘ k (pos (suc n)) = refl
  ℤ→ℤAbGroup/-ₘ k (negsuc n) =
    sym (GroupTheory.invInv (ℤGroup/ (suc k))
      (ℤ→ℤAbGroup/ (suc k) (-ℤ negsuc n)))

  ℤ→ℤAbGroup/- : (k : ℕ) (x : ℤ)
    → ℤ→ℤAbGroup/ k (-ℤ x)
     ≡ AbGroupStr.-_ (snd (ℤAbGroup/ k)) (ℤ→ℤAbGroup/ k x)
  ℤ→ℤAbGroup/- zero x = refl
  ℤ→ℤAbGroup/- (suc k) x = ℤ→ℤAbGroup/-ₘ k x

  ℤ→ℤAbGroup/sucℤ : (k : ℕ) (y : ℤ)
    → ℤ→ℤAbGroup/ (suc k) (sucℤ y)
     ≡ ℤ→ℤAbGroup/ (suc k) 1 +ₘ (ℤ→ℤAbGroup/ (suc k) y)
  ℤ→ℤAbGroup/sucℤ k (pos n) =
    Σ≡Prop (λ _ → isProp<ᵗ)
           (mod+mod≡mod (suc k) 1 n)
  ℤ→ℤAbGroup/sucℤ zero (negsuc n) =
    isContr→isProp
      ((zero , tt)
      , uncurry λ { zero q  → Σ≡Prop (λ _ → isProp<ᵗ) refl ; (suc x) ()}) _ _
  ℤ→ℤAbGroup/sucℤ (suc k) (negsuc zero) =
    sym (+ₘ-rCancel (modInd (suc k) 1 , <→<ᵗ (mod< (suc k) 1)))
  ℤ→ℤAbGroup/sucℤ (suc k') (negsuc (suc n)) = lem
    where
    k = suc k'
    one' x y : (ℤAbGroup/ suc k) .fst
    one' = pos (suc zero) modℤ k
    x = pos (suc n) modℤ k
    y = pos (suc (suc n)) modℤ k

    lem' : y ≡ one' +ₘ x
    lem' = Σ≡Prop (λ _ → isProp<ᵗ)
                  (mod+mod≡mod (suc k) (suc zero) (suc n))

    lem : -ₘ x ≡ one' +ₘ -ₘ y
    lem = sym (+ₘ-lUnit (-ₘ x))
     ∙ cong (_-ₘ x) (sym (+ₘ-rCancel y))
     ∙ +ₘ-assoc y (-ₘ y) (-ₘ x)
     ∙ cong (y +ₘ_) (+ₘ-comm (-ₘ y) (-ₘ x))
     ∙ cong (_+ₘ (-ₘ x -ₘ y)) lem'
     ∙ +ₘ-assoc one' x (((-ₘ x) -ₘ y))
     ∙ cong (one' +ₘ_)
            (sym (+ₘ-assoc x (-ₘ x) (-ₘ y))
           ∙ cong (_-ₘ y) (+ₘ-rCancel x)
           ∙ +ₘ-lUnit (-ₘ y) )

  suc∸1mod≡ : (k : ℕ) → (suc k ∸ (1 mod suc k)) mod suc k ≡ k
  suc∸1mod≡ zero = refl
  suc∸1mod≡ (suc k) = <→mod≡id _ _ (0 , refl)

  ℤ→ℤAbGroup/predℤ : (k : ℕ) (y : ℤ)
    → ℤ→ℤAbGroup/ (suc k) (predℤ y)
     ≡ (-ₘ ℤ→ℤAbGroup/ (suc k) 1) +ₘ (ℤ→ℤAbGroup/ (suc k) y)
  ℤ→ℤAbGroup/predℤ k (pos zero) = sym (+ₘ-rUnit _)
  ℤ→ℤAbGroup/predℤ k (pos (suc n)) = Σ≡Prop (λ _ → isProp<ᵗ) goal
    where
    -- ih : ℤ→ℤAbGroup/ (suc k) (predℤ (pos n)) ≡
    --       -ₘ ℤ→ℤAbGroup/ (suc k) 1 +ₘ ℤ→ℤAbGroup/ (suc k) (pos n)
    -- ih = ℤ→ℤAbGroup/predℤ k (pos n)
    goal : n mod suc k ≡ (((suc k ∸ (1 mod suc k)) mod suc k) +ℕ (suc n mod suc k)) mod suc k
    goal = n mod suc k   ≡⟨ mod-rUnit _ _ ⟩
           (n +ℕ suc k) mod suc k
                         ≡⟨ cong (_mod suc k) (+-comm n (suc k) ∙ sym (+-suc _ _)) ⟩
           (k +ℕ suc n) mod suc k
                         ≡⟨ cong (λ x → (x +ℕ suc n) mod suc k) (sym (suc∸1mod≡ _)) ⟩
           (((suc k ∸ (1 mod suc k)) mod suc k +ℕ suc n) mod suc k)
                         ≡⟨ sym (mod-lCancel _ _ _) ⟩
           ((((suc k ∸ (1 mod suc k)) +ℕ suc n)) mod suc k)
                         ≡⟨ mod+mod≡mod _ _ _ ⟩
           ((((suc k ∸ (1 mod suc k)) mod suc k) +ℕ (suc n mod suc k)) mod suc k)
                ∎
  ℤ→ℤAbGroup/predℤ k (negsuc n) =
      ℤ→ℤAbGroup/- (suc k) (pos (suc (suc n)))
    ∙ cong -ₘ_ (ℤ→ℤAbGroup/sucℤ k (pos (suc n)))
    ∙ GroupTheory.invDistr (ℤGroup/ (suc k))
        (ℤ→ℤAbGroup/ (suc k) 1) (ℤ→ℤAbGroup/ (suc k) (pos (suc n)))
    ∙ +ₘ-comm (-ₘ (ℤ→ℤAbGroup/ (suc k) (pos (suc n))))
              (-ₘ (ℤ→ℤAbGroup/ (suc k) 1))

  ℤ→ℤAbGroup/isHomPos : (k x : ℕ) (y : ℤ)
    → ℤ→ℤAbGroup/ (suc k) (pos x +ℤ y)
     ≡ ℤ→ℤAbGroup/ (suc k) (pos x) +ₘ ℤ→ℤAbGroup/ (suc k) y
  ℤ→ℤAbGroup/isHomPos k zero y = cong (_modℤ k) (+Comm 0 y)
    ∙ sym (+ₘ-lUnit (y modℤ k))
  ℤ→ℤAbGroup/isHomPos k (suc x) y =
    cong (ℤ→ℤAbGroup/ (suc k)) (sym (sucℤ+ (pos x) y))
    ∙ ℤ→ℤAbGroup/sucℤ k (pos x +ℤ y)
    ∙ cong₂ _+ₘ_ refl (ℤ→ℤAbGroup/isHomPos k x y)
    ∙ sym (+ₘ-assoc _ _ _)
    ∙ cong₂ _+ₘ_ (sym (ℤ→ℤAbGroup/sucℤ k (pos x))) refl

  ℤ→ℤAbGroup/isHom : (k : ℕ) (x y : ℤ)
    → ℤ→ℤAbGroup/ (suc k) (x +ℤ y)
     ≡ ℤ→ℤAbGroup/ (suc k) x +ₘ ℤ→ℤAbGroup/ (suc k) y
  ℤ→ℤAbGroup/isHom k (pos n) y = ℤ→ℤAbGroup/isHomPos k n y
  ℤ→ℤAbGroup/isHom k (negsuc zero) x =
    cong (_modℤ k) (+Comm -1 x) ∙ ℤ→ℤAbGroup/predℤ k x
  ℤ→ℤAbGroup/isHom k (negsuc (suc n)) x =
      cong (ℤ→ℤAbGroup/ (suc k))
           (cong (_+ℤ x) (+Comm _ _)
           ∙ sym (+Assoc -1 (negsuc n) x)
           ∙ (+Comm -1 (negsuc n +ℤ x)))
    ∙ ℤ→ℤAbGroup/predℤ k (negsuc n +ℤ x)
    ∙ cong₂ _+ₘ_ refl (ℤ→ℤAbGroup/isHom k (negsuc n) x)
    ∙ sym (+ₘ-assoc _ _ _)
    ∙ cong₂ _+ₘ_ (sym (ℤ→ℤAbGroup/predℤ k (negsuc n))) refl

-- Finally, ℤ → ℤAbGroup/ as a group hom
open ℤ→ℤAbGroup/Lemmas public

ℤ→ℤAbGroup/Hom : (k : ℕ) → AbGroupHom ℤAbGroup (ℤAbGroup/ k)
fst (ℤ→ℤAbGroup/Hom k) = ℤ→ℤAbGroup/ k
snd (ℤ→ℤAbGroup/Hom zero) = idGroupHom .snd
snd (ℤ→ℤAbGroup/Hom (suc k)) = makeIsGroupHom (ℤ→ℤAbGroup/isHom k)

-- ℤAbGroup/' → ℤAbGroup/
ℤAbGroup/'→ℤAbGroup/ : (k : ℤ)
  → AbGroupHom (ℤAbGroup/' k) (ℤAbGroup/ (abs k))
ℤAbGroup/'→ℤAbGroup/ k =
  /ImElim _
    (ℤ→ℤAbGroup/Hom (abs k))
    (Σ≡Prop (λ _ → isPropIsGroupHom _ _)
      (funExt λ x → cong (ℤ→ℤAbGroup/ (abs k)) (sym (ℤ·≡· k x)) ∙ main k x))
  where
  main : (k x : ℤ)
    → ℤ→ℤAbGroup/ (abs k) (k ·ℤ x)
     ≡ AbGroupStr.0g (snd (ℤAbGroup/ abs k))
  main (pos zero) x = refl
  main (pos (suc n)) (pos k) =
      cong (_modℤ n) (sym (pos·pos (suc n) k))
    ∙ Σ≡Prop (λ _ → isProp<ᵗ)
             (cong (_mod suc n) (·-comm (suc n) k) ∙ zero-charac-gen (suc n) k)
  main (pos (suc n)) (negsuc k) =
      cong (_modℤ n) (pos·negsuc (suc n) k
                    ∙ cong -ℤ_ (sym (pos·pos (suc n) (suc k))))
    ∙ cong -ₘ_ (Σ≡Prop (λ _ → isProp<ᵗ)
               (cong (_mod (suc n)) (·-comm (suc n) (suc k))
               ∙ zero-charac-gen (suc n) (suc k)))
    ∙ -ₘ-fzero _
  main (negsuc n) (pos k) =
    cong (_modℤ n) (negsuc·pos n k
                  ∙ cong -ℤ_ (sym (pos·pos (suc n) k)))
    ∙ ℤ→ℤAbGroup/- (suc n) (pos (suc n ·ℕ k))
    ∙ cong -ₘ_ (Σ≡Prop (λ _ → isProp<ᵗ)
                 (cong (_mod (suc n)) (·-comm (suc n) k)
                 ∙ zero-charac-gen (suc n) k))
    ∙ -ₘ-fzero _
  main (negsuc n) (negsuc k) =
    cong (_modℤ n) (negsuc·negsuc n k)
    ∙ main (pos (suc n)) (pos (suc k))


-- ℤAbGroup/ → ℤAbGroup/'
ℤAbGroup/→ℤAbGroup/'Fun : (k : ℤ)
  → fst (ℤAbGroup/ (abs k)) → fst (ℤAbGroup/' k)
ℤAbGroup/→ℤAbGroup/'Fun (pos zero) = [_]
ℤAbGroup/→ℤAbGroup/'Fun (pos (suc n)) x = [ pos (fst x) ]
ℤAbGroup/→ℤAbGroup/'Fun (negsuc n) x = [ pos (fst x) ]

-- The fun preserves inversion
ℤAbGroup/→ℤAbGroup/'Fun-inv : (k : ℤ) (x : fst (ℤAbGroup/ abs k))
  → ℤAbGroup/→ℤAbGroup/'Fun k (AbGroupStr.-_ (snd (ℤAbGroup/ abs k)) x)
    ≡ AbGroupStr.-_ (snd (ℤAbGroup/' k)) (ℤAbGroup/→ℤAbGroup/'Fun k x)
ℤAbGroup/→ℤAbGroup/'Fun-inv (pos zero) = λ _ → refl
ℤAbGroup/→ℤAbGroup/'Fun-inv (pos (suc n)) (zero , r) =
  cong [_] (cong pos (cong fst (cong -ₘ_
    (Σ≡Prop (λ _ → isProp<ᵗ) {u = (zero , tt)} refl)
    ∙ -ₘ-fzero n)))
ℤAbGroup/→ℤAbGroup/'Fun-inv (pos (suc n)) (suc x' , r) =
    sym (+IdL t)
  ∙ cong₂ _+*_ (sym (+InvL [ pos x ])) refl
  ∙ sym (+Assoc* (-* [ pos x ]) [ pos x ] t)
  ∙ cong (λ w → (-* [ pos x ]) +* w) main
  ∙ +IdR _
  where
  open AbGroupStr (snd (ℤAbGroup/' (pos (suc n))))
    renaming (_+_ to _+*_ ; -_ to -*_ ; +Assoc to +Assoc* )
    hiding (+Comm)

  x = suc x'
  t = [ pos (fst ((AbGroupStr.- snd (ℤAbGroup/ suc n)) (x , r))) ]

  main : [ pos x ] +* t ≡ [ 0 ]
  main = cong [_] (sym (pos+ _ _)
    ∙ cong pos ((cong (x +ℕ_)
                     ((λ _ → fst (-ₘ (x , r))) ∙ -ₘ< {n = n} x' r))
    ∙ cong (1 +ℕ_) (+-comm x' (n ∸ x') ∙ ≤-∸-+-cancel (≤-trans (1 , refl) (pred-≤-pred (<ᵗ→< {suc x'} r))))))
    ∙ eq/ _ _ ∣ 1 , sym (ℤ·≡· (pos (suc n)) 1)
                  ∙ ·Comm (pos (suc n)) 1 ∣₁

ℤAbGroup/→ℤAbGroup/'Fun-inv (negsuc n) (zero , r) =
  cong [_]
    (cong pos
      (cong fst
        (cong -ₘ_ (Σ≡Prop (λ _ → isProp<ᵗ)
                   {u = (zero , tt)} refl) ∙ -ₘ-fzero n)))
ℤAbGroup/→ℤAbGroup/'Fun-inv (negsuc n) (suc x' , r) =
    sym (+IdL t) -- sym (+IdL t)
  ∙ cong₂ _+*_ (sym (+InvL [ pos x ])) refl
  ∙ sym (+Assoc* (-* [ pos x ]) [ pos x ] t)
  ∙ cong (λ w → (-* [ pos x ]) +* w) main
  ∙ +IdR _ --  _
  where
  open AbGroupStr (snd (ℤAbGroup/' (negsuc n)))
    renaming (_+_ to _+*_ ; -_ to -*_ ; +Assoc to +Assoc* )
    hiding (+Comm)
  x = suc x'
  t = [ pos (fst ((AbGroupStr.- snd (ℤAbGroup/ suc n)) (x , r))) ]

  helper : x' +ℕ (n ∸ x') ≡ n
  helper = +-comm x' (n ∸ x')
   ∙ ≤-∸-+-cancel {m = x'} {n = n}
      (≤-trans (1 , refl) (pred-≤-pred (<ᵗ→< {suc x'} r)))

  main : [ pos x ] +* t ≡ [ 0 ]
  main = cong [_]
     (sym (pos+ _ _)
   ∙ cong pos (cong (x +ℕ_) ((λ _ → fst (-ₘ (x , r))) ∙ -ₘ< {n = n} x' r)
   ∙ λ i → suc (helper i)))
   ∙ eq/ _ _ ∣ -1
   , (sym (ℤ·≡· (negsuc n) -1)
   ∙ ·Comm (negsuc n) (negsuc 0)) ∣₁

-- Main result: ℤAbGroup/ ≅ ℤAbGroup/'
ℤAbGroup/≅ℤAbGroup/' : (k : ℤ)
  → AbGroupIso (ℤAbGroup/' k) (ℤAbGroup/ (abs k))
Iso.fun (fst (ℤAbGroup/≅ℤAbGroup/' k)) = ℤAbGroup/'→ℤAbGroup/ k .fst
Iso.inv (fst (ℤAbGroup/≅ℤAbGroup/' k)) = ℤAbGroup/→ℤAbGroup/'Fun k
Iso.sec (fst (ℤAbGroup/≅ℤAbGroup/' (pos zero))) _ = refl
Iso.sec (fst (ℤAbGroup/≅ℤAbGroup/' (pos (suc n)))) x =
  Σ≡Prop (λ _ → isProp<ᵗ) (<→mod≡id _ _ (<ᵗ→< (snd x)))
Iso.sec (fst (ℤAbGroup/≅ℤAbGroup/' (negsuc n))) x =
  Σ≡Prop (λ _ → isProp<ᵗ) (<→mod≡id _ _ (<ᵗ→< (snd x)))
Iso.ret (fst (ℤAbGroup/≅ℤAbGroup/' (pos zero))) =
  SQ.elimProp (λ _ → squash/ _ _) λ _ → refl
Iso.ret (fst (ℤAbGroup/≅ℤAbGroup/' (pos (suc n)))) =
  SQ.elimProp (λ _ → squash/ _ _)
  λ { (pos n) → lem n
    ; (negsuc a) →
      ℤAbGroup/→ℤAbGroup/'Fun-inv (pos (suc n)) (pos (suc a) modℤ n)
      ∙ cong (AbGroupStr.-_ (snd (ℤAbGroup/' (pos (suc n))))) (lem (suc a))}
  where
  lem : (a : ℕ) → [ pos (fst (pos a modℤ n)) ] ≡ [ pos a ]
  lem a = cong [_] (cong pos λ _ → a mod suc n)
        ∙ (eq/ _ _ ∣ -ℤ pos (quotient a / suc n)
                   , sym (ℤ·≡· (pos (suc n)) (-ℤ pos (quotient a / suc n)))
                   ∙ sym (-DistR· (pos (suc n)) (pos (quotient a / suc n)))
                   ∙ cong -ℤ_ (sym (pos·pos _ _))
                   ∙ +Comm _ 0
                   ∙ cong₂ _+ℤ_ (sym (AbGroupStr.+InvR (snd ℤAbGroup) _)) refl
                   ∙ sym (+Assoc _ _ _)
                   ∙ cong₂ _+ℤ_ refl
                      (sym (-Dist+ (pos (a mod (suc n)))
                               (pos (suc n ·ℕ (quotient a / suc n))))
                      ∙ cong -ℤ_ (sym (pos+ (remainder a / suc n)
                                (suc n ·ℕ (quotient a / suc n)))
                      ∙ cong pos (≡remainder+quotient (suc n) a))) ∣₁)
Iso.ret (fst (ℤAbGroup/≅ℤAbGroup/' (negsuc n))) =
  SQ.elimProp (λ _ → squash/ _ _)
  λ { (pos n) → lem n
    ; (negsuc a) →
      ℤAbGroup/→ℤAbGroup/'Fun-inv (negsuc n) (pos (suc a) modℤ n)
      ∙ cong (AbGroupStr.-_ (snd (ℤAbGroup/' (negsuc n)))) (lem (suc a))}
  where
  lem : (a : ℕ) → [ pos (fst (pos a modℤ n)) ] ≡ [ pos a ]
  lem a = cong [_] (cong pos λ _ → a mod suc n)
        ∙ (eq/ _ _ ∣ pos (quotient a / suc n)
                   , sym (ℤ·≡· (negsuc n) (pos (quotient a / suc n)))
                   ∙ negsuc·pos n (quotient a / suc n)
                   ∙ cong -ℤ_ (sym (pos·pos _ _))
                   ∙ +Comm _ 0
                   ∙ cong₂ _+ℤ_ (sym (AbGroupStr.+InvR (snd ℤAbGroup) _)) refl
                   ∙ sym (+Assoc _ _ _)
                   ∙ cong₂ _+ℤ_ refl
                      (sym (-Dist+ (pos (a mod (suc n)))
                               (pos (suc n ·ℕ (quotient a / suc n))))
                      ∙ cong -ℤ_ (sym (pos+ (remainder a / suc n)
                                (suc n ·ℕ (quotient a / suc n)))
                      ∙ cong pos (≡remainder+quotient (suc n) a))) ∣₁)
snd (ℤAbGroup/≅ℤAbGroup/' k) = ℤAbGroup/'→ℤAbGroup/ k .snd

-- Hom(ℤ/d , A) is the d-torsion of A
module _ {ℓ : Level} (A : AbGroup ℓ) (d : ℕ) where
  private
    A' = AbGroup→Group A
    module A = AbGroupStr (snd A)

    quotHom : GroupHom ℤGroup (AbGroup→Group (ℤAbGroup/' (pos d)))
    quotHom = [_] , makeIsGroupHom λ _ _ → refl

    ℤ·Hom : fst A → GroupHom ℤGroup A'
    ℤ·Hom a = (_ℤ[ A' ]· a) , makeIsGroupHom (distrℤ· A' a)

  AbGroupHomℤ/'Iso : Iso (AbGroupHom (ℤAbGroup/' (pos d)) A) (fst (A [ d ]ₜ))
  Iso.fun AbGroupHomℤ/'Iso f = fst f [ 1 ] ,
      sym (homPresℤ· (compGroupHom quotHom f) 1 (pos d))
    ∙ cong (fst f) (eq/ _ _ ∣ 1 , refl ∣₁)
    ∙ IsGroupHom.pres1 (snd f)
  Iso.inv AbGroupHomℤ/'Iso (a , p) =
    /ImElim (multₗHom ℤAbGroup (pos d)) (ℤ·Hom a)
      (GroupHom≡ (funExt λ z →
          homPresℤ· (ℤ·Hom a) z (pos d)
        ∙ homPresℤ· (multₗHom A (pos d)) a z
        ∙ cong (z ℤ[ A' ]·_) p
        ∙ rUnitℤ· A' z))
  Iso.sec AbGroupHomℤ/'Iso (a , p) = Σ≡Prop (λ _ → A.is-set _ _) (A.+IdR a)
  Iso.ret AbGroupHomℤ/'Iso f =
    GroupHom≡ (funExt (SQ.elimProp (λ _ → A.is-set _ _) λ z →
        sym (homPresℤ· (compGroupHom quotHom f) 1 z)
      ∙ cong (λ w → fst f [ w ]) (rUnitℤ·ℤ z)))

  AbGroupHomℤ/Iso : Iso (AbGroupHom (ℤAbGroup/ d) A) (fst (A [ d ]ₜ))
  AbGroupHomℤ/Iso =
    compIso (AbGroupHomPrecompIso A (invGroupIso (ℤAbGroup/≅ℤAbGroup/' (pos d))))
            AbGroupHomℤ/'Iso

-- The d-torsion of ℤ/n has gcd(d , n) elements
private
  <-·ʳ-nz : {a b c : ℕ} → ¬ c ≡ 0 → a < b → a ·ℕ c < b ·ℕ c
  <-·ʳ-nz {c = zero} p _ = ⊥.rec (p refl)
  <-·ʳ-nz {c = suc c} _ q = <-·ʳ q

  <-·-cancelʳ' : {a b c : ℕ} → a ·ℕ c < b ·ℕ c → a < b
  <-·-cancelʳ' {a} {b} p with splitℕ-< a b
  ... | inl q = q
  ... | inr q = ⊥.rec (<-asym p (≤-·ʳ q))

  inj-·nz : {a b c : ℕ} → ¬ c ≡ 0 → a ·ℕ c ≡ b ·ℕ c → a ≡ b
  inj-·nz {c = zero} p _ = ⊥.rec (p refl)
  inj-·nz {c = suc c} _ q = inj-·sm q

  ∣-cancelʳ-nz : {a b c : ℕ} → ¬ c ≡ 0 → (a ·ℕ c) ∣ (b ·ℕ c) → a ∣ b
  ∣-cancelʳ-nz {c = zero} p _ = ⊥.rec (p refl)
  ∣-cancelʳ-nz {c = suc c} _ q = ∣-cancelʳ c q

  ·-swap : (a b c e : ℕ) → (a ·ℕ b) ·ℕ (c ·ℕ e) ≡ (a ·ℕ e) ·ℕ (b ·ℕ c)
  ·-swap a b c e =
      sym (·-assoc a b (c ·ℕ e))
    ∙ cong (a ·ℕ_) (·-assoc b c e ∙ ·-comm (b ·ℕ c) e)
    ∙ ·-assoc a e (b ·ℕ c)

  mod≡0→∣ : (m y : ℕ) → y mod suc m ≡ 0 → suc m ∣ y
  mod≡0→∣ m y p =
    ∣ quotient y / suc m
    , ·-comm _ (suc m) ∙ cong (_+ℕ suc m ·ℕ (quotient y / suc m)) (sym p)
                       ∙ ≡remainder+quotient (suc m) y ∣₁

  ∣→mod≡0 : (m y : ℕ) → suc m ∣ y → y mod suc m ≡ 0
  ∣→mod≡0 m y = PT.rec (isSetℕ _ _)
    λ (c , p) → cong (_mod suc m) (sym p) ∙ zero-charac-gen (suc m) c

module _ (d m : ℕ) where
  private
    n = suc m
    g = gcd d n

    n' = ∣-untrunc (gcd[m,n]∣n d n) .fst
    d' = ∣-untrunc (gcd[m,n]∣m d n) .fst

    n'g≡n : n' ·ℕ g ≡ n
    n'g≡n = ∣-untrunc (gcd[m,n]∣n d n) .snd

    gn'≡n : g ·ℕ n' ≡ n
    gn'≡n = ·-comm g n' ∙ n'g≡n

    d'g≡d : d' ·ℕ g ≡ d
    d'g≡d = ∣-untrunc (gcd[m,n]∣m d n) .snd

    g≢0 : ¬ g ≡ 0
    g≢0 = ¬gcdSuc≡0 d m

    n'≢0 : ¬ n' ≡ 0
    n'≢0 p = snotz (sym gn'≡n ∙ cong (g ·ℕ_) p ∙ sym (0≡m·0 g))

    -- The solutions of d · x ≡ 0 mod n are the multiples of n'
    multiple : (x : ℕ) → n ∣ (d ·ℕ x) → Σ[ k ∈ ℕ ] k ·ℕ n' ≡ x
    multiple x p = ∣-untrunc (∣-cancelʳ-nz g≢0
      (subst2 _∣_ (sym n'g≡n) (·-comm g x)
        (subst (n ∣_) (gcd-factorʳ d n x) (gcd-greatest p (∣-left x)))))

  Fin-gcd-Iso : Iso (Fin (gcd d (suc m)))
                    (Σ[ x ∈ Fin (suc m) ] suc m ∣ (d ·ℕ fst x))
  Iso.fun Fin-gcd-Iso (k , p) =
      (k ·ℕ n' , <→<ᵗ (subst (k ·ℕ n' <_) gn'≡n (<-·ʳ-nz n'≢0 (<ᵗ→< p))))
    , ∣ d' ·ℕ k , cong ((d' ·ℕ k) ·ℕ_) (sym n'g≡n)
                ∙ ·-swap d' k n' g
                ∙ cong (_·ℕ (k ·ℕ n')) d'g≡d ∣₁
  Iso.inv Fin-gcd-Iso ((x , p) , q) =
      multiple x q .fst
    , <→<ᵗ (<-·-cancelʳ' (subst2 _<_ (sym (multiple x q .snd)) (sym gn'≡n) (<ᵗ→< p)))
  Iso.sec Fin-gcd-Iso ((x , p) , q) =
    Σ≡Prop (λ _ → isProp∣) (Σ≡Prop (λ _ → isProp<ᵗ) (multiple x q .snd))
  Iso.ret Fin-gcd-Iso (k , p) =
    Σ≡Prop (λ _ → isProp<ᵗ) (inj-·nz n'≢0 (multiple (k ·ℕ n') _ .snd))

  private
    ℤ·-toℕ : (d : ℕ) (x : Fin n)
      → fst (pos d ℤ[ AbGroup→Group (ℤAbGroup/ n) ]· x) ≡ (d ·ℕ fst x) mod n
    ℤ·-toℕ zero x = refl
    ℤ·-toℕ (suc d) x = cong (λ y → (fst x +ℕ y) mod n) (ℤ·-toℕ d x)
                     ∙ sym (mod-rCancel n (fst x) (d ·ℕ fst x))

  ℤ/Torsion≃Fin : fst ((ℤAbGroup/ suc m) [ d ]ₜ) ≃ Fin (gcd d (suc m))
  ℤ/Torsion≃Fin =
    compEquiv
      (Σ-cong-equiv-snd λ x → propBiimpl→Equiv (isSetFin _ _) isProp∣
        (λ p → mod≡0→∣ m _ (sym (ℤ·-toℕ d x) ∙ cong fst p))
        (λ q → Σ≡Prop (λ _ → isProp<ᵗ) (ℤ·-toℕ d x ∙ ∣→mod≡0 m _ q)))
      (invEquiv (isoToEquiv Fin-gcd-Iso))
