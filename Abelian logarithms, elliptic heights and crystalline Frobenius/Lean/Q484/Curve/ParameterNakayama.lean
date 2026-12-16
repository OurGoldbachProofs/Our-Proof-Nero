import Q484.Local.ParameterIdeal

namespace Q484.Curve
open Q484.Local
open scoped Pointwise

variable {k R ι : Type} [Field k] [CommRing R] [Algebra k R]

set_option maxHeartbeats 1400000 in
theorem parameter_nakayama [Algebra.FiniteType k R] (e : R →ₐ[k] k) (p : ι → R)
    (h : RingHom.ker e.toRingHom ≤ Ideal.span (Set.range (parameterDiff e p)) ⊔
      (RingHom.ker e.toRingHom) ^ 2) :
    ∃ r : R, e r = 1 ∧ ∀ x : R, r • KaehlerDifferential.D k R x ∈
      Submodule.span R (Set.range fun j => KaehlerDifferential.D k R (p j)) := by
  let m := RingHom.ker e.toRingHom
  let D := KaehlerDifferential.D k R
  let N := Submodule.span R (Set.range fun j => D (p j))
  let P : Submodule R (KaehlerDifferential k R) := ⊤
  let V := N ⊔ m • P
  have hm (a b : R) (ha : a ∈ m) : a • D b ∈ V :=
    (show m • P ≤ V from le_sup_right) (Submodule.smul_mem_smul ha (show D b ∈ P from trivial))
  let J : Ideal R :=
    { carrier := {x | x ∈ m ∧ D x ∈ V}
      zero_mem' := ⟨m.zero_mem, by rw [map_zero]; exact V.zero_mem⟩
      add_mem' := by
        intro a b ha hb
        exact ⟨m.add_mem ha.1 hb.1, by rw [map_add]; exact V.add_mem ha.2 hb.2⟩
      smul_mem' := by
        intro a b hb
        refine ⟨m.smul_mem a hb.1, ?_⟩
        change D (a*b) ∈ V
        rw [D.leibniz]
        exact V.add_mem (V.smul_mem a hb.2) (hm b a hb.1) }
  have hJ : m ≤ J := by
    refine h.trans (sup_le (Ideal.span_le.mpr ?_) ?_)
    · rintro _ ⟨j,rfl⟩
      refine ⟨?_,?_⟩
      · change e (p j - algebraMap k R (e (p j))) = 0
        simp
      · change D (p j - algebraMap k R (e (p j))) ∈ V
        rw [map_sub, D.map_algebraMap, sub_zero]
        exact (show N ≤ V from le_sup_left) (show D (p j) ∈ N from Submodule.subset_span ⟨j,rfl⟩)
    · rw [pow_two]
      apply Ideal.mul_le.mpr
      intro a ha b hb
      refine ⟨m.mul_mem_left a hb, ?_⟩
      change D (a*b) ∈ V
      rw [D.leibniz]
      exact V.add_mem (hm a b ha) (hm b a hb)
  have hv : P ≤ V := by
    change ⊤ ≤ V
    rw [← KaehlerDifferential.span_range_derivation k R]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hx : x - algebraMap k R (e x) ∈ m := by
      change e (x - algebraMap k R (e x)) = 0
      simp
    have ht : D (x - algebraMap k R (e x)) ∈ V := (hJ hx).2
    rw [map_sub, D.map_algebraMap, sub_zero] at ht
    exact ht
  obtain ⟨r,hr,hN⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (show P.FG from Module.Finite.fg_top) le_rfl (show P ≤ N ⊔ m • P from hv)
  change e (r-1) = 0 at hr
  rw [map_sub, map_one, sub_eq_zero] at hr
  exact ⟨r,hr,fun x => hN (Submodule.smul_mem_pointwise_smul _ _ P (show D x ∈ P from trivial))⟩

theorem parameter_derivation {L : Type} [Field L] [Algebra k L]
    (φ : R →ₐ[k] L) (p : ι → R) (r : R) (hr : φ r ≠ 0)
    (h : ∀ x : R, r • KaehlerDifferential.D k R x ∈
      Submodule.span R (Set.range fun j => KaehlerDifferential.D k R (p j)))
    (D : Derivation k L L) (hp : ∀ j, D (φ (p j)) = 0) (x : R) : D (φ x) = 0 := by
  letI : Algebra R L := φ.toRingHom.toAlgebra
  letI : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  let d : Derivation k R L :=
    { toLinearMap := D.toLinearMap.comp φ.toLinearMap
      map_one_eq_zero' := by change D (φ 1) = 0; simp
      leibniz' := by
        intro a b
        change D (φ (a*b)) = φ a * D (φ b) + φ b * D (φ a)
        rw [map_mul, D.leibniz]
        rfl }
  have hle : Submodule.span R (Set.range fun j => KaehlerDifferential.D k R (p j)) ≤
      LinearMap.ker d.liftKaehlerDifferential := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]
    exact hp j
  have hx := LinearMap.mem_ker.mp (hle (h x))
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D] at hx
  exact (mul_eq_zero.mp (show φ r * D (φ x) = 0 from hx)).resolve_left hr

end Q484.Curve

