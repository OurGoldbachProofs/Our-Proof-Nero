import Q473Plus.Surface.StandardChart
import Q473Plus.Surface.ZeroImage
import Q473Plus.Surface.RefineOpen

namespace Q473Plus.Surface
open NormedSpace Filter Topology Q473Plus.Exact
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
variable {p : ℕ} [Fact p.Prime] (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    [CompactSpace G]

set_option maxHeartbeats 1800000 in
theorem initial_profile (symp : standardDualGroup G) (bch : SurfaceBCH p) (D c a b v w e f q : ℤ_[p]) (L : ℕ)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1) (hc : c ∣ (p : ℤ_[p])^L)
    (F : (SurfaceEnd p)ˣ)
    (hF : ∀ X, F.val (rationalVector p X) = rationalVector p
      (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq X).val)

    (count : ℕ → ℕ → ℕ)
    (idx : ∀ᶠ j : ℕ in atTop, ((surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup.map
        (fourScale p j)).relIndex (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup = p^(count j 0))
    (profile : ∀ᶠ j : ℕ in atTop, surfaceProfile D c a b v w L j
      (symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq)
      (count j)) :
    ∀ᶠ j : ℕ in atTop, ∃ V : Subgroup G, IsOpen (V : Set G) ∧ (∀ x : V, ∃ y : V, y^2 = x) ∧
    (integralCoinvariants (V.map G.subtype) 0).toAddSubgroup.index = p^(count j 0) ∧
    ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K)
      (B : LayerCoordinates p (Fin 4) A.Points),
      (dualFrame (LayerCoordinates.representation (Gal K) B).range F).range = V.map (dualFrame G F) →
      ∀ h : ℕ, 0 < h → Nat.card (PrimaryTower A p h) = p^(count j h) := by
  let E := symplecticBasis D ((p : ℤ_[p])^L) v w e f q (pow_ne_zero L (NeZero.ne _)) he hf hq
  let ι := dualFrame G F
  obtain ⟨k,inj,ct,inside,near⟩ := standard_chart bch G symp F
  have data := bch
  obtain ⟨_,_,hr,P,nbhd,small,left,_⟩ := data
  filter_upwards [idx,op_small P nbhd,eventually_ge_atTop (4*L+3),profile,eventually_ge_atTop (k+4*L),
    profile_open_subgroup (G := G) bch D c a b v w e f q L he hf hq hc] with j idj sub hj pr depth op
  obtain ⟨F',U,hF',_,mem,readout⟩ := pr
  have unique : F' = F := Units.ext (surface_operator_ext (fun X => (hF' X).trans (hF X).symm))
  subst F'
  have smallU : U ≤ ι.range := by
    intro g hg
    obtain ⟨_,⟨M,hM,rfl⟩,eq⟩ := (mem g).mp hg
    obtain ⟨N,hN,eN⟩ := scaled_chart_depth D c a b v w e f q L j k depth he hf hq F hF M hM
    obtain ⟨u,hu⟩ := inside N hN
    exact ⟨u,Units.ext (hu.symm.trans ((congrArg exp eN).trans eq))⟩
  have smallZ : ∀ g : (SurfaceEnd p)ˣ, (∃ x ∈ scalarLattice p j, exp x = g.val) → g ∈ ι.range := by
    rintro g ⟨x,hx,eq⟩
    obtain ⟨s,rfl⟩ := (scalar_mem j x).mp hx
    obtain ⟨N,hN,eN⟩ := scalar_chart_depth E F hF j k (by omega) s
    obtain ⟨u,hu⟩ := inside N hN
    exact ⟨u,Units.ext (hu.symm.trans ((congrArg exp eN).trans eq))⟩

  obtain ⟨W,wo,sq,lo,hi⟩ := op F hF ι inj ct (near _ (by omega)) U mem smallU smallZ
  let J := U.comap ι
  have jw : J ≤ W := by
    let O : OpenSubgroup G := ⟨W,wo⟩
    have cw : IsClosed (W.map ι : Set (SurfaceEnd p)ˣ) := (O.isClosed.isCompact.image ct).isClosed
    have inc := lo.trans (Subgroup.topologicalClosure_minimal _ le_rfl cw)
    intro x hx
    obtain ⟨y,hy,ey⟩ := inc (show ι x ∈ U from hx)
    exact inj ey ▸ hy
  have ju : J.map ι = U := by
    apply le_antisymm (Subgroup.map_le_iff_le_comap.mpr le_rfl)
    intro g hg
    obtain ⟨x,rfl⟩ := smallU hg
    exact ⟨x,hg,rfl⟩
  have eq : (dualFrame (J.map G.subtype) F).range = U :=
    (dualFrame_range G _ F J rfl).trans ju
  have ind : (integralCoinvariants (J.map G.subtype) 0).toAddSubgroup.index = p^(count j 0) := by
    rw [zero_image hr _ D c a b v w L j hj E F hF
      (fun x hx => small x (sub _ _ _ _ _ hx)) (fun x hx => left x (sub _ _ _ _ _ hx))
      (by rw [eq]; exact mem)]
    exact idj
  obtain ⟨V,vo,vs,jv,vw,diff⟩ := refine_open G W J wo sq jw
    (by rw [ind]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  refine ⟨V,vo,vs,by rw [diff,ind],?_⟩
  intro K _ _ A B eq'
  apply readout K A B
  · rw [eq']
    exact (show U ≤ V.map ι by rw [← ju]; exact Subgroup.map_mono jv).trans
      (Subgroup.le_topologicalClosure _)
  · rw [eq']
    exact (Subgroup.topologicalClosure_mono (Subgroup.map_mono vw)).trans hi

end Q473Plus.Surface
