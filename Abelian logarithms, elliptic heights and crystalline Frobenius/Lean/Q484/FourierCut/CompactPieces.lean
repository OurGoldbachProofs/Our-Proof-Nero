import Q484.Arch.ExponentialContinuous
import Q484.FourierCut.Sublevel

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.FourierCut
open Q484.Geometry Q484.Readout Q484.Arch Q484.TangentBase Metric

theorem compactPiecesOfOpenCover {I : Type*} {d : ℕ} (U : I → Set (Fin d → ℂ))
    (ho : ∀ i, IsOpen (U i)) (hv : ∀ y ∈ complexCube d, ∃ i, y ∈ U i) :
    ∃ (p : ℕ) (idx : Fin p → I) (K : Fin p → Set (Fin d → ℂ)) (δ : Fin p → ℝ),
      (∀ i, IsCompact (K i)) ∧ (complexCube d ⊆ ⋃ i, K i) ∧
      (∀ i, 0 < δ i) ∧ (∀ i, cthickening (δ i) (K i) ⊆ U (idx i)) ∧
      (∀ i, (cthickening (δ i) (K i)).Nonempty) ∧ (∀ i, (K i).Nonempty) ∧
      (∀ i, K i ⊆ complexCube d) := by
  classical
  choose ix hi using fun y : complexCube d => hv y y.property
  choose r hr hsub using fun y : complexCube d =>
    Metric.nhds_basis_closedBall.mem_iff.mp ((ho (ix y)).mem_nhds (hi y))
  let P := fun y : complexCube d => complexCube d ∩ closedBall y.val (r y)
  have hk (y : complexCube d) : IsCompact (P y) :=
    cube_compact.inter_right isClosed_closedBall
  have hn (y : complexCube d) : (P y).Nonempty :=
    ⟨y.val, y.property, mem_closedBall_self (hr y).le⟩
  choose w hw hw' using fun y : complexCube d =>
    (hk y).exists_cthickening_subset_open (ho (ix y))
      (fun _ h => hsub y h.2)
  have cov : complexCube d ⊆ ⋃ y : complexCube d, ball y.val (r y) :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr _)⟩
  obtain ⟨s, hs⟩ := cube_compact.elim_finite_subcover
    (fun y : complexCube d => ball y.val (r y)) (fun _ => isOpen_ball) cov
  let e := (Fintype.equivFin ↥s).symm
  let a := fun i => (e i).val
  refine ⟨_, fun i => ix (a i), fun i => P (a i), fun i => w (a i),
    fun i => hk (a i), ?_, fun i => hw (a i), fun i => hw' (a i), ?_,
    fun i => hn (a i), fun _ => Set.inter_subset_left⟩
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hs hy)
    obtain ⟨i, hi'⟩ := e.surjective ⟨z, hz⟩
    refine Set.mem_iUnion.mpr ⟨i, hy, ?_⟩
    change y ∈ closedBall (a i).val (r (a i))
    have h : a i = z := congrArg Subtype.val hi'
    rw [h]
    exact ball_subset_closedBall hyz
  · intro i
    obtain ⟨y, hy⟩ := hn (a i)
    exact ⟨y, closedBall_subset_cthickening hy (w (a i))
      (mem_closedBall_self (hw (a i)).le)⟩

attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 2400000

theorem compactPieces
    {F : Type} [Field F] [Algebra F ℂ] {A : AbelianVariety F}
    {E : VectorExtension A} {n d : ℕ} {I : Type*}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hx : complexExponential E exp)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (b : fieldRows E.total ℂ) (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    (T : I → Over (Spec (.of F))) (j : ∀ i, T i ⟶ E.total)
    [∀ i, IsOpenImmersion (j i).left]
    (hcov : ∀ x : E.total.left, ∃ i, x ∈ (j i).left ''ᵁ ⊤) :
    ∃ (p : ℕ) (idx : Fin p → I) (K : Fin p → Set (Fin d → ℂ)) (δ : Fin p → ℝ),
      (∀ i, IsCompact (K i)) ∧ (complexCube d ⊆ ⋃ i, K i) ∧
      (∀ i, 0 < δ i) ∧ (∀ i, ∀ y ∈ cthickening (δ i) (K i),
        (b + exp (u.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (j (idx i)).left ''ᵁ ⊤) ∧
      (∀ i, (cthickening (δ i) (K i)).Nonempty) ∧ (∀ i, (K i).Nonempty) ∧
      (∀ i, K i ⊆ complexCube d) := by
  have := E.ambientTopologicalAddGroup ℂ
  let f : (Fin d → ℂ) → E.ambientPoints ℂ := fun y => b + exp (u.symm (M y))
  have hc : Continuous f := continuous_const.add ((hx.continuous u).comp M.continuous)
  let V := fun i => {x : E.ambientPoints ℂ |
    x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (j i).left ''ᵁ ⊤}
  have ho (i) : IsOpen (V i) :=
    fieldPoint_domain_open (A := E.total) (L := ℂ) ((j i).left ''ᵁ ⊤)
  exact compactPiecesOfOpenCover (fun i => f ⁻¹' V i) (fun i => (ho i).preimage hc)
    (fun y _ => hcov ((f y).toMul.left (⊥ : PrimeSpectrum ℂ)))

end Q484.FourierCut
