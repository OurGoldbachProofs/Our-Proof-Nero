import Mathlib

namespace Q484.Stopping

variable {K A B U D : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup U] [Module K U]
  [AddCommGroup D] [Module K D]

/-- L1246 in coordinates with γW the first summand. -/
def graphProjection (f : B →ₗ[K] A) : A × B →ₗ[K] A :=
  LinearMap.fst K A B - f.comp (LinearMap.snd K A B)

theorem graph_mem (f : B →ₗ[K] A) (x : A × B) :
    x ∈ LinearMap.ker (graphProjection f) ↔ x.1 = f x.2 := by
  change x.1 - f x.2 = 0 ↔ _
  exact sub_eq_zero

theorem graph_complement (f : B →ₗ[K] A) :
    IsCompl (LinearMap.ker (LinearMap.snd K A B))
      (LinearMap.ker (graphProjection f)) := by
  constructor
  · apply disjoint_iff.mpr
    apply bot_unique
    intro x hx
    obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.mp hx
    change x.2 = 0 at h₁
    have h := (graph_mem f x).mp h₂
    rw [h₁, map_zero] at h
    change x = 0
    exact Prod.ext h h₁
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨(x.1 - f x.2, 0), rfl, (f x.2, x.2),
      (graph_mem f _).mpr rfl, by ext <;> simp⟩

theorem graph_unique (C : Submodule K (A × B))
    (h : IsCompl (LinearMap.ker (LinearMap.snd K A B)) C) :
    ∃! f : B →ₗ[K] A, LinearMap.ker (graphProjection f) = C := by
  let p := (LinearMap.snd K A B).comp C.subtype
  have hi : Function.Injective p := by
    intro x y he
    apply sub_eq_zero.mp
    apply Subtype.ext
    have hz : p (x - y) = 0 := by rw [map_sub, he, sub_self]
    exact (Submodule.disjoint_def.mp h.disjoint) (x - y).val hz (x - y).property
  have hs : Function.Surjective p := by
    intro b
    have hm : ((0 : A), b) ∈ LinearMap.ker (LinearMap.snd K A B) ⊔ C := by
      rw [h.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hm
    change x.2 = 0 at hx
    refine ⟨⟨y, hy⟩, ?_⟩
    change y.2 = b
    simpa [hx] using congrArg Prod.snd he
  let e := LinearEquiv.ofBijective p ⟨hi, hs⟩
  let f := (LinearMap.fst K A B).comp (C.subtype.comp e.symm.toLinearMap)
  have hf : ∀ b, (f b, b) ∈ C := by
    intro b
    have he : (e.symm b).val = (f b, b) := Prod.ext rfl (e.apply_symm_apply b)
    rw [← he]
    exact (e.symm b).property
  refine ⟨f, ?_, ?_⟩
  · ext x
    rw [graph_mem]
    constructor
    · intro hx
      have hm := hf x.2
      rw [← hx] at hm
      exact hm
    · intro hx
      have he : (⟨x, hx⟩ : C) = e.symm x.2 := e.injective (e.apply_symm_apply x.2).symm
      exact congrArg (fun z : C => z.val.1) he
  · intro g hg
    apply LinearMap.ext
    intro b
    have hm := hf b
    rw [← hg, graph_mem] at hm
    exact hm.symm

/-- U represents W/I embedded in the second summand by j. The quotient
of γW by I is D, and a is the induced first coordinate modulo I. -/
def restrictedProjection (j : U →ₗ[K] B) (q : A →ₗ[K] D) (a : U →ₗ[K] D)
    (f : B →ₗ[K] A) : U →ₗ[K] D := a - q.comp (f.comp j)

theorem restricted_surjective (j : U →ₗ[K] B) (q : A →ₗ[K] D) (a : U →ₗ[K] D)
    (hj : Function.Injective j) (hq : Function.Surjective q) :
    Function.Surjective (restrictedProjection j q a) := by
  obtain ⟨p, hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  intro t
  refine ⟨s.comp ((a - t).comp p), ?_⟩
  apply LinearMap.ext
  intro x
  have hpx : p (j x) = x := DFunLike.congr_fun hp x
  have hsy : ∀ y, q (s y) = y := fun y => DFunLike.congr_fun hs y
  change a x - q (s ((a - t) (p (j x)))) = t x
  rw [hpx, hsy, LinearMap.sub_apply, sub_sub_cancel]

/-- Translation identifies every pair of fibers, hence uniformity. -/
noncomputable def restrictedFiberEquiv (j : U →ₗ[K] B) (q : A →ₗ[K] D)
    (a : U →ₗ[K] D) (g h : B →ₗ[K] A) :
    {f // restrictedProjection j q a f = restrictedProjection j q a g} ≃
    {f // restrictedProjection j q a f = restrictedProjection j q a h} where
  toFun f := ⟨f.val - g + h, by
    have he := f.property
    unfold restrictedProjection at *
    rw [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
      LinearMap.comp_sub, sub_eq_zero.mpr (sub_right_inj.mp he), zero_add]⟩
  invFun f := ⟨f.val - h + g, by
    have he := f.property
    unfold restrictedProjection at *
    rw [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
      LinearMap.comp_sub, sub_eq_zero.mpr (sub_right_inj.mp he), zero_add]⟩
  left_inv f := Subtype.ext (by change f.val - g + h - h + g = f.val; abel)
  right_inv f := Subtype.ext (by change f.val - h + g - g + h = f.val; abel)

/-- On W, write the coordinate maps as u,v. The intersection with
the first summand is ker v in W and its image under u in A. -/
theorem quotient_coordinates (u : U →ₗ[K] A) (v : U →ₗ[K] B) :
    ∃ (j : (U ⧸ LinearMap.ker v) →ₗ[K] B)
      (a : (U ⧸ LinearMap.ker v) →ₗ[K] (A ⧸ (LinearMap.ker v).map u)),
      Function.Injective j ∧
      Function.Surjective (restrictedProjection j ((LinearMap.ker v).map u).mkQ a) ∧
      ∀ (f : B →ₗ[K] A) (x : U),
        restrictedProjection j ((LinearMap.ker v).map u).mkQ a f
          ((LinearMap.ker v).mkQ x) =
        ((LinearMap.ker v).map u).mkQ (graphProjection f (u x, v x)) := by
  let I := LinearMap.ker v
  let j := I.liftQ v le_rfl
  have hj : Function.Injective j := by
    intro x y h
    obtain ⟨b, rfl⟩ := I.mkQ_surjective x
    obtain ⟨c, rfl⟩ := I.mkQ_surjective y
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero I).mpr
    change v (b - c) = 0
    rw [map_sub, sub_eq_zero]
    exact h
  have hz : I ≤ LinearMap.ker ((I.map u).mkQ.comp u) := by
    intro x hx
    change (I.map u).mkQ (u x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, hx, rfl⟩
  let a := I.liftQ ((I.map u).mkQ.comp u) hz
  refine ⟨j, a, hj, restricted_surjective j _ a hj (I.map u).mkQ_surjective, ?_⟩
  intro f x
  exact (map_sub (I.map u).mkQ (u x) (f (v x))).symm

end Q484.Stopping
