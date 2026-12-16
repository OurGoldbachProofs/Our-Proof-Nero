import Q484.Rank.Milne

namespace Q484.Rank
open Q484.Geometry

variable {J X G : Type*} [Fintype J] [AddCommGroup X] [Group G] [DistribMulAction G X]

private theorem sum_hom_eval {Y : Type*} [AddCommGroup Y]
    (q : J → X →+ Y) (x : X) : (∑ j, q j) x = ∑ j, q j x := by
  let ev : (X →+ Y) →+ Y :=
    { toFun := fun f => f x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum ev q Finset.univ

theorem projectionTrace_equivariant (q : J → X →+ X)
    (hperm : ∀ σ : G, ∃ e : Equiv.Perm J, ∀ j x, q (e j) (σ • x) = σ • q j x)
    (σ : G) (x : X) : (∑ j, q j) (σ • x) = σ • (∑ j, q j) x := by
  obtain ⟨e, he⟩ := hperm σ
  rw [sum_hom_eval, sum_hom_eval, Finset.smul_sum]
  exact (Equiv.sum_comp e (fun j => q j (σ • x))).symm.trans
    (Finset.sum_congr rfl fun j _ => he j x)

theorem projectionTrace_mem (C : AddSubgroup X) (q : J → X →+ X)
    (himage : ∀ j x, q j x ∈ C) (x : X) : (∑ j, q j) x ∈ C := by
  rw [sum_hom_eval]
  exact C.sum_mem fun j _ => himage j x

theorem projectionTrace_restrict (C : AddSubgroup X) (q : J → X →+ X) (n : ℕ)
    (hres : ∀ j, ∀ x ∈ C, q j x = n • x) (x : X) (hx : x ∈ C) :
    (∑ j, q j) x = (Fintype.card J * n) • x := by
  rw [sum_hom_eval, Finset.sum_congr rfl (fun j _ => hres j x hx),
    Finset.sum_const, Finset.card_univ, mul_smul]

variable {ι P : Type*} [AddCommGroup P]

theorem projectionTrace_rows (geometric : AddSubgroup ((ι → P) →+ P))
    (q : J → (ι → P) →+ (ι → P))
    (hgeom : ∀ j i, (detectorProjection i).comp (q j) ∈ geometric) (i : ι) :
    (detectorProjection i).comp (∑ j, q j) ∈ geometric := by
  have he : (detectorProjection i).comp (∑ j, q j) =
      ∑ j, (detectorProjection i).comp (q j) := by
    apply AddMonoidHom.ext
    intro x
    simp only [AddMonoidHom.comp_apply, sum_hom_eval, map_sum]
  rw [he]
  exact geometric.sum_mem fun j _ => hgeom j i

/-- Trace of a finite orbit of quasi-projections. The positive multiplier
is retained integrally, so no division by the orbit size is required. -/
theorem projectionTrace_split [Nonempty J] [DistribMulAction G P]
    (C : AddSubgroup (ι → P)) (maps geometric : AddSubgroup ((ι → P) →+ P))
    (q : J → (ι → P) →+ (ι → P)) (n : ℕ) (hn : 0 < n)
    (himage : ∀ j x, q j x ∈ C) (hres : ∀ j, ∀ x ∈ C, q j x = n • x)
    (hperm : ∀ σ : G, ∃ e : Equiv.Perm J, ∀ j x, q (e j) (σ • x) = σ • q j x)
    (hgeom : ∀ j i, (detectorProjection i).comp (q j) ∈ geometric)
    (hdesc : ∀ f ∈ geometric, (∀ (σ : G) x, f (σ • x) = σ • f x) → f ∈ maps) :
    ∃ (m : ℕ) (e : (ι → P) →+ (ι → P)), 0 < m ∧
      (∀ i, (detectorProjection i).comp e ∈ maps) ∧
      (∀ y, e y ∈ C) ∧ (∀ y ∈ C, e y = m • y) := by
  refine ⟨Fintype.card J * n, ∑ j, q j, Nat.mul_pos Fintype.card_pos hn, ?_,
    projectionTrace_mem C q himage, projectionTrace_restrict C q n hres⟩
  intro i
  apply hdesc _ (projectionTrace_rows geometric q hgeom i)
  intro σ x
  exact congrArg (detectorProjection i) (projectionTrace_equivariant q hperm σ x)

end Q484.Rank

