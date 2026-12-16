import Mathlib

namespace Q484.Crystal
open KaehlerDifferential

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

theorem cyclic_alternating_zero (w : M) (hw : ∀ m : M, ∃ c : A, c • w = m)
    (f : M [⋀^Fin 2]→ₗ[A] N) (v : Fin 2 → M) : f v = 0 := by
  choose c hc using fun i => hw (v i)
  have he : v = fun i => c i • w := (funext hc).symm
  rw [he]
  have hz : f (fun _ => w) = 0 := f.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  exact (f.toMultilinearMap.map_smul_univ c (fun _ => w)).trans
    (by change _ • f (fun _ => w) = 0; rw [hz, smul_zero])

theorem cyclic_wedge_zero (w : M) (hw : ∀ m : M, ∃ c : A, c • w = m) :
    Subsingleton (⋀[A]^2 M) := by
  have h : (⊤ : Submodule A (⋀[A]^2 M)) ≤ ⊥ := by
    rw [← exteriorPower.ιMulti_span A 2 M, Submodule.span_le]
    rintro _ ⟨v,rfl⟩
    exact (Submodule.mem_bot A).mpr (cyclic_alternating_zero w hw (exteriorPower.ιMulti A 2) v)
  exact ⟨fun x y => sub_eq_zero.mp ((Submodule.mem_bot A).mp (h (by trivial :
    x - y ∈ (⊤ : Submodule A (⋀[A]^2 M)))))⟩

theorem cyclic_relation {a b : A} (hab : IsCoprime a b) (x y : M)
    (he : a • x + b • y = 0) :
    ∃ w : M, b • w = x ∧ (-a) • w = y := by
  obtain ⟨u,v,h⟩ := hab
  refine ⟨v • x - u • y, ?_, ?_⟩
  · calc
      _ = (u*a + v*b) • x - u • (a • x + b • y) := by module
      _ = x := by rw [he,h,one_smul,smul_zero,sub_zero]
  · calc
      _ = (u*a + v*b) • y - v • (a • x + b • y) := by module
      _ = y := by rw [he,h,one_smul,smul_zero,sub_zero]

variable (R : Type*) [CommRing R] [Algebra R A]

theorem kahler_cyclic_of_pair (x y : A)
    (gen : ∀ z : A, ∃ t ∈ Algebra.adjoin R ({x,y} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin R ({x,y} : Set A))
    {a b : A} (hab : IsCoprime a b) (he : a • D R A x + b • D R A y = 0) :
    ∃ w : Ω[A⁄R], ∀ m : Ω[A⁄R], ∃ c : A, c • w = m := by
  obtain ⟨w,hx,hy⟩ := cyclic_relation hab _ _ he
  let S := Submodule.span A ({w} : Set Ω[A⁄R])
  have h : ∀ z ∈ Algebra.adjoin R ({x,y} : Set A), D R A z ∈ S := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro t ht
      rcases ht with rfl | ht
      · exact Submodule.mem_span_singleton.mpr ⟨b,hx⟩
      · obtain rfl : t = y := ht
        exact Submodule.mem_span_singleton.mpr ⟨-a,hy⟩
    · simp
    · intro i j _ _ hi hj
      rw [map_add]
      exact S.add_mem hi hj
    · intro i j _ _ hi hj
      rw [Derivation.leibniz]
      exact S.add_mem (S.smul_mem i hj) (S.smul_mem j hi)
  have htop : ⊤ ≤ S := by
    rw [← span_range_derivation, Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    obtain ⟨t,ht,hu,hzt⟩ := gen z
    rw [show D R A z = hu.unit⁻¹ • (D R A (z*t) - z • D R A t) by
      simp [smul_smul, Units.smul_def]]
    exact S.smul_mem (↑hu.unit⁻¹ : A) (S.sub_mem (h _ hzt) (S.smul_mem z (h _ ht)))
  exact ⟨w,fun m => Submodule.mem_span_singleton.mp (htop (by trivial :
    m ∈ (⊤ : Submodule A Ω[A⁄R])))⟩

end Q484.Crystal
