import Q473.Group.Degree

namespace Q473Plus.Lie
open Matrix Module Submodule
variable {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [Monoid G] {d : ℕ}

private theorem span_weight_mul (χ : G →* Ω) (x y : Ω)
    (hx : x ∈ Submodule.span k (Set.range χ)) (hy : y ∈ Submodule.span k (Set.range χ)) :
    x*y ∈ Submodule.span k (Set.range χ) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g,rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h,rfl⟩ := hb
      exact Submodule.subset_span ⟨g*h,map_mul χ g h⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

private theorem span_inv_of_finite (S : Submodule k Ω) [FiniteDimensional k S]
    (one : (1 : Ω) ∈ S) (mul : ∀ x y : Ω, x ∈ S → y ∈ S → x*y ∈ S)
    (x : Ω) (hx : x ∈ S) : x⁻¹ ∈ S := by
  by_cases h : x = 0
  · rw [h,_root_.inv_zero]; exact S.zero_mem
  let f : S →ₗ[k] S :=
    { toFun := fun a => ⟨x*a.val,mul x a.val hx a.property⟩
      map_add' := fun a b => Subtype.ext (mul_add x a.val b.val)
      map_smul' := fun c a => Subtype.ext (mul_smul_comm c x a.val) }
  have hinj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (mul_left_cancel₀ h (congrArg Subtype.val hab))
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f) rfl).mp hinj ⟨1,one⟩
  have hxy : x * y.val = 1 := congrArg Subtype.val hy
  have he : x⁻¹ = y.val := mul_left_cancel₀ h ((mul_inv_cancel₀ h).trans hxy.symm)
  rw [he]
  exact y.property

theorem weight_degree (A : G → Matrix (Fin d) (Fin d) k) (χ : G →* Ω)
    (v : Fin d → Ω) (hv : v ≠ 0)
    (heigen : ∀ g, ((A g).map (algebraMap k Ω)).mulVec v = χ g • v) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ Module.finrank k L ≤ d ∧
      ∃ w : Fin d → L, w ≠ 0 ∧ ∀ g, ∃ c : L, (A g).map (algebraMap k L) *ᵥ w = c • w := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  let r : Fin d → Ω := fun i => v i / v j
  let S := Submodule.span k (Set.range χ)
  let T := Submodule.span k (Set.range r)
  have sub : S ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have he : χ g = ∑ i, A g j i • r i := by
      have hg : (∑ i, algebraMap k Ω (A g j i) * v i) = χ g * v j :=
        congrFun (heigen g) j
      simp only [r,Algebra.smul_def,← mul_div_assoc,← Finset.sum_div,hg,mul_div_cancel_right₀ _ hj]
    rw [he]
    exact T.sum_mem fun i _ => T.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have : FiniteDimensional k T := Module.Finite.span_of_finite k (Set.finite_range r)
  have : FiniteDimensional k S :=
    FiniteDimensional.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
  have one : (1 : Ω) ∈ S := Submodule.subset_span ⟨1,map_one χ⟩
  let L : IntermediateField k Ω :=
    { carrier := S
      add_mem' := fun ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      one_mem' := one
      mul_mem' := fun ha hb => span_weight_mul χ _ _ ha hb
      algebraMap_mem' := fun c => by
        change algebraMap k Ω c ∈ S
        simpa only [Algebra.smul_def,mul_one] using S.smul_mem c one
      inv_mem' := fun a ha => span_inv_of_finite S one (span_weight_mul χ) a ha }
  have bound : Module.finrank k S ≤ d :=
    (Submodule.finrank_mono sub).trans ((finrank_range_le_card (R := k) r).trans
      (Fintype.card_fin d).le)
  refine ⟨L,show FiniteDimensional k S by infer_instance,bound,?_⟩
  let ψ : G → L := fun g => ⟨χ g,show χ g ∈ S from Submodule.subset_span (Set.mem_range_self g)⟩
  have hmap (g : G) : ((A g).map (algebraMap k L)).map (algebraMap L Ω) =
      (A g).map (algebraMap k Ω) := by
    ext i j'
    exact (IsScalarTower.algebraMap_apply k L Ω (A g i j')).symm
  obtain ⟨w,hw,he⟩ := Q473.GroupTheory.exists_commonEigenvector_of_scalarExtension
    (fun g => (A g).map (algebraMap k L)) ψ v hv (by
      intro g
      rw [hmap]
      exact heigen g)
  exact ⟨w,hw,fun g => ⟨ψ g,he g⟩⟩

end Q473Plus.Lie
