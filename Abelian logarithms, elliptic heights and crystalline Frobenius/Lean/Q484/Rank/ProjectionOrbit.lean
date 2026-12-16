import Q484.Rank.ProjectionTrace

namespace Q484.Rank
open Q484.Geometry

variable {G X Y : Type*} [Group G] [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction G X] [DistribMulAction G Y]

def conjugateAdd (σ : G) (f : X →+ Y) : X →+ Y where
  toFun x := σ • f (σ⁻¹ • x)
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]

theorem conjugateAdd_one (f : X →+ Y) : conjugateAdd (1 : G) f = f := by
  ext x
  simp [conjugateAdd]

theorem conjugateAdd_mul (σ τ : G) (f : X →+ Y) :
    conjugateAdd σ (conjugateAdd τ f) = conjugateAdd (σ * τ) f := by
  ext x
  simp [conjugateAdd, mul_smul]

theorem conjugateAdd_perm (q : X →+ X) (σ : G) :
    ∃ e : Equiv.Perm (Set.range (fun τ : G => conjugateAdd τ q)),
      ∀ j x, (e j).val (σ • x) = σ • j.val x := by
  let act (τ : G) (j : Set.range (fun ρ : G => conjugateAdd ρ q)) :
      Set.range (fun ρ : G => conjugateAdd ρ q) :=
    ⟨conjugateAdd τ j.val, by
      obtain ⟨ρ, h⟩ := j.property
      exact ⟨τ * ρ, by rw [← h, conjugateAdd_mul]⟩⟩
  have cancel (τ ρ : G) (h : τ * ρ = 1) (j) : act τ (act ρ j) = j := by
    apply Subtype.ext
    change conjugateAdd τ (conjugateAdd ρ j.val) = j.val
    rw [conjugateAdd_mul, h, conjugateAdd_one]
  refine ⟨⟨act σ, act σ⁻¹, cancel _ _ (inv_mul_cancel σ),
    cancel _ _ (mul_inv_cancel σ)⟩, ?_⟩
  intro j x
  change σ • j.val (σ⁻¹ • σ • x) = σ • j.val x
  rw [inv_smul_smul]

variable {ι P : Type*} [AddCommGroup P] [DistribMulAction G P]

theorem projectionOrbit_split (C : AddSubgroup (ι → P))
    (maps geometric : AddSubgroup ((ι → P) →+ P))
    (q : (ι → P) →+ (ι → P)) (n : ℕ) (hn : 0 < n)
    (himage : ∀ x, q x ∈ C) (hres : ∀ x ∈ C, q x = n • x)
    (hC : ∀ σ : G, ∀ x ∈ C, σ • x ∈ C)
    (hfinite : (Set.range (fun σ : G => conjugateAdd σ q)).Finite)
    (hgeom : ∀ i, (detectorProjection i).comp q ∈ geometric)
    (hstable : ∀ σ : G, ∀ f ∈ geometric, conjugateAdd σ f ∈ geometric)
    (hdesc : ∀ f ∈ geometric, (∀ (σ : G) x, f (σ • x) = σ • f x) → f ∈ maps) :
    HasQuasiProjection C maps := by
  classical
  let J := Set.range (fun σ : G => conjugateAdd σ q)
  let _ : Fintype J := hfinite.fintype
  let _ : Nonempty J := ⟨⟨_, 1, rfl⟩⟩
  refine projectionTrace_split C maps geometric (fun j : J => j.val) n hn ?_ ?_
    (conjugateAdd_perm q) ?_ hdesc
  · rintro ⟨_, σ, rfl⟩ x
    exact hC σ _ (himage _)
  · rintro ⟨_, σ, rfl⟩ x hx
    change σ • q (σ⁻¹ • x) = n • x
    rw [hres _ (hC σ⁻¹ x hx)]
    let a : (ι → P) →+ (ι → P) :=
      { toFun := fun y => σ • y
        map_zero' := smul_zero σ
        map_add' := smul_add σ }
    change a (n • (σ⁻¹ • x)) = n • x
    rw [map_nsmul]
    exact congrArg (n • ·) (smul_inv_smul σ x)
  · rintro ⟨_, σ, rfl⟩ i
    exact hstable σ _ (hgeom i)

end Q484.Rank
