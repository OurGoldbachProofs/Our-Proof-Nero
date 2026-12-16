import Q473Plus.Exact.RealizationAway

namespace Q473Plus.Exact.Words

variable {n : ℕ} {R : Type*} [CommRing R]

def splitPair (x y : (Fin n → R) × (Fin n → R)) : R :=
  (∑ a, x.1 a * y.2 a) - ∑ a, x.2 a * y.1 a

theorem shear_pair (i j : Fin n) (hij : i ≠ j)
    (x y : (Fin n → R) × (Fin n → R)) :
    splitPair (shear i j x) (shear i j y) = splitPair x y := by
  have e (u v : Fin n → R) :
      (∑ a, (u a + if a = i then u j else 0) * (v a - if a = j then v i else 0)) =
      ∑ a, u a * v a := by
    simp [add_mul,mul_sub,mul_ite,ite_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,hij,hij.symm]
  unfold splitPair
  change (∑ a, (x.1 a + if a = i then x.1 j else 0) * (y.2 a - if a = j then y.2 i else 0)) -
    (∑ a, (x.2 a - if a = j then x.2 i else 0) * (y.1 a + if a = i then y.1 j else 0)) = _
  rw [e]
  congr 1
  simpa only [mul_comm] using e y.1 x.2

def shearEquiv (i j : Fin n) (hij : i ≠ j) :
    ((Fin n → R) × (Fin n → R)) ≃ₗ[R] ((Fin n → R) × (Fin n → R)) where
  toFun := shear i j
  invFun x := (fun a => x.1 a - if a = i then x.1 j else 0,
    fun a => x.2 a + if a = j then x.2 i else 0)
  left_inv x := by apply Prod.ext <;> funext a <;> simp [shear,hij,hij.symm]
  right_inv x := by apply Prod.ext <;> funext a <;> simp [shear,hij,hij.symm]
  map_add' x y := by apply Prod.ext <;> funext a <;> simp [shear] <;> split_ifs <;> abel
  map_smul' c x := by
    apply Prod.ext <;> funext a <;> simp [shear,mul_add,mul_sub,mul_ite]

theorem full_symplectic_fixed_zero {G : Type*} [Group G]
    [MulAction G ((Fin n → R) × (Fin n → R))] (hn : 3 ≤ n)
    (full : ∀ e : ((Fin n → R) × (Fin n → R)) ≃ₗ[R] ((Fin n → R) × (Fin n → R)),
      (∀ x y, splitPair (e x) (e y) = splitPair x y) → ∃ g : G, ∀ x, g • x = e x)
    (h : ℕ) (x : (Fin n → R) × (Fin n → R))
    (fixed : ∀ g ∈ Subgroup.derivedSeries G h, g • x = x) : x = 0 := by
  apply away_fixed_zero hn _ h x fixed
  intro i j hij
  exact full (shearEquiv i j hij) (shear_pair i j hij)

def reducePair {S : Type*} [CommRing S] (f : R →+* S)
    (x : (Fin n → R) × (Fin n → R)) : (Fin n → S) × (Fin n → S) :=
  (f ∘ x.1,f ∘ x.2)

theorem integral_symplectic_fixed_zero {G S : Type*} [Group G] [CommRing S]
    [MulAction G ((Fin n → S) × (Fin n → S))] (hn : 3 ≤ n)
    (f : R →+* S) (sur : Function.Surjective f)
    (full : ∀ e : ((Fin n → R) × (Fin n → R)) ≃ₗ[R] ((Fin n → R) × (Fin n → R)),
      (∀ x y, splitPair (e x) (e y) = splitPair x y) →
      ∃ g : G, ∀ x, g • reducePair f x = reducePair f (e x))
    (h : ℕ) (x : (Fin n → S) × (Fin n → S))
    (fixed : ∀ g ∈ Subgroup.derivedSeries G h, g • x = x) : x = 0 := by
  apply away_fixed_zero hn _ h x fixed
  intro i j hij
  obtain ⟨g,hg⟩ := full (shearEquiv i j hij) (shear_pair i j hij)
  refine ⟨g,?_⟩
  intro z
  choose u hu using fun a => sur (z.1 a)
  choose v hv using fun a => sur (z.2 a)
  have hz : reducePair f (u,v) = z := Prod.ext (funext hu) (funext hv)
  rw [← hz,hg]
  change reducePair f (shear i j (u,v)) = shear i j (reducePair f (u,v))
  apply Prod.ext <;> funext a <;> simp [reducePair,shear] <;> split_ifs <;> simp

theorem away_level_fixed_zero {G : Type*} [Group G] {ℓ : ℕ} [Fact ℓ.Prime] (m : ℕ)
    [MulAction G ((Fin n → ZMod (ℓ^m)) × (Fin n → ZMod (ℓ^m)))] (hn : 3 ≤ n)
    (full : ∀ e : ((Fin n → ℤ_[ℓ]) × (Fin n → ℤ_[ℓ])) ≃ₗ[ℤ_[ℓ]]
        ((Fin n → ℤ_[ℓ]) × (Fin n → ℤ_[ℓ])),
      (∀ x y, splitPair (e x) (e y) = splitPair x y) →
      ∃ g : G, ∀ x, g • reducePair (PadicInt.toZModPow m) x =
        reducePair (PadicInt.toZModPow m) (e x))
    (h : ℕ) (x : (Fin n → ZMod (ℓ^m)) × (Fin n → ZMod (ℓ^m)))
    (fixed : ∀ g ∈ Subgroup.derivedSeries G h, g • x = x) : x = 0 :=
  integral_symplectic_fixed_zero hn (PadicInt.toZModPow m)
    (fun y => ⟨(y.val : ℤ_[ℓ]), by simp⟩) full h x fixed

end Q473Plus.Exact.Words
