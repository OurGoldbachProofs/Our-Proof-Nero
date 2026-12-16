import Q473Plus.Exact.RealizationPadic

namespace Q473Plus.Exact.Words

variable {n : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

def killPlane (K : Type*) [CommRing K] (first last middle : Fin n) :
    Submodule K (Module.Dual K ((Fin n → K) × (Fin n → K))) where
  carrier := {f | ∀ x : K × K, f (planeMap first last middle x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x
    rw [LinearMap.add_apply,hf x,hg x,add_zero]
  smul_mem' := by intro c f hf x; rw [LinearMap.smul_apply,hf x,smul_zero]

theorem killPlane_stable (first last middle : Fin n)
    (g : ((Fin n → K) × (Fin n → K)) →ₗ[K] ((Fin n → K) × (Fin n → K)))
    (hg : ∀ x, g x = x) (f : Module.Dual K ((Fin n → K) × (Fin n → K)))
    (hf : f ∈ killPlane K first last middle) :
    f.comp g ∈ killPlane K first last middle := by
  intro x
  rw [LinearMap.comp_apply,hg]
  exact hf x

theorem plane_double_annihilator (first last middle : Fin n) (hm : middle ≠ last)
    (v : (Fin n → K) × (Fin n → K)) :
    (∀ f ∈ killPlane K first last middle, f v = 0) ↔
    v ∈ (planeMap first last middle).range := by
  constructor
  · intro hv
    refine ⟨(v.2 first,v.1 middle),?_⟩
    apply Prod.ext
    · funext i
      by_cases hi : i = middle
      · simp [hi,planeMap,hm]
      let f : Module.Dual K ((Fin n → K) × (Fin n → K)) :=
        { toFun := fun z => (if i = last then z.2 first else 0) - z.1 i
          map_add' := by intro x y; simp; split_ifs <;> abel
          map_smul' := by intro c x; simp [mul_sub,mul_ite] }
      have hf : f ∈ killPlane K first last middle := by
        intro x
        simp [f,planeMap,hi]
      have e : (if i = last then v.2 first else 0) - v.1 i = 0 := hv f hf
      simpa [planeMap,hi] using sub_eq_zero.mp e
    · funext i
      by_cases hi : i = first
      · simp [hi,planeMap]
      let f : Module.Dual K ((Fin n → K) × (Fin n → K)) :=
        { toFun := fun z => z.2 i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      have hf : f ∈ killPlane K first last middle := by
        intro x
        simp [f,planeMap,hi]
      have e : v.2 i = 0 := hv f hf
      simp [planeMap,hi,e]
  · rintro ⟨x,rfl⟩ f hf
    exact hf x

theorem dual_quotient_lattice (p : ℕ) [Fact p.Prime]
    (first last middle : Fin n) (hm : middle ≠ last) :
    {v | ∀ f ∈ killPlane (ZMod p) first last middle, f (residueReduction p n v) = 0} =
    (↑((planeMap first last middle).range.comap (residueReduction p n)) :
      Set ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))) := by
  ext v
  exact plane_double_annihilator first last middle hm _

end Q473Plus.Exact.Words
