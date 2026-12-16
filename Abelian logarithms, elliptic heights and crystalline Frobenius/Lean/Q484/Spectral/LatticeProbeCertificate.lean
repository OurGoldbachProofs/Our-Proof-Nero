import Q484.Spectral.LatticeProbeSelected
namespace Q484.Spectral
open Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split in
set_option maxHeartbeats 3200000 in
theorem latticeProbeCertificate (b q : ℕ) (ε l u : ℝ) 
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M W A L T : ℝ) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
    (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop)
    (lift : ∀ K d, admissible K d →
      ∃ (H : OrdinarySystem ↥(latticeLocations P))
        (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
        (t : (Fin r → Fin R) → ℝ) (a : ℝ), 0 ≤ a ∧ d ∈ Set.Icc (0:ℝ) T ∧
            (∀ p : GridProfile r R l u,
              (∑ o, sweepCellValue p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t o / R) ≤
                gridAllowance r R (M+3*W) (A-M) L l u 0 0 p) ∧
            (∀ o (B : (∀ s, latticeBlockAlphabet P s) → ℂ), B ≠ 0 →
              a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P) B) / log 2) ≤
                t o * (log ((Q o).value (latticeBlockAlphabet P) B) / log 2) / R) ∧
            (∀ U : (∀ y, latticeBoundaryAlphabet P y) → ℂ, U ≠ 0 →
              d * (log (K.placed (latticeMeshMap P x origin hR hδ) (latticeBoundaryAlphabet P) U) / log 2) ≤
                a * (log (H.value (latticeBoundaryAlphabet P) U) / log 2) +
                  latticeMeshLoss P x origin hR hδ))
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R * (↑(R^(r+2) : ℕ) : ℝ)) :
    let N := R^(r+2)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R
    let snap := latticeMeshMap P x origin hR hδ
    ∃ Y V : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet P) s) → ℂ,
        Y ≠ 0 ∧
        (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
        (∀ {h : Fin r → ℝ} (d : PortChoice P h),
          Function.Bijective (fun z : {z // Y z ≠ 0} => (latticeMeshEquiv d snap z.val).2)) ∧
        (∀ z, ∃ p a : ℤ,
          Y z = V z +
            ((2 ^ ⌈rate * N⌉₊ * (p : ℝ) : ℝ) : ℂ) +
            (((a : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
          |(a : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate * N))) ∧
        ∀ K d, admissible K d →
          d * (log (K.value (incidenceBasis snap (latticeBoundaryAlphabet P)) V) / log 2) ≤
            gridUniformCost r R (M+3*W) (A-M) L l u
              (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ T := by
  intro N rate snap
  obtain ⟨seq, _, w, hw⟩ := latticeProbeSelected c E Z G split b q ε l u he hq hu hl hZ hG
    x origin hR hδ M W A L T hl0 hu0
  obtain ⟨ternary, proj, errors, upper⟩ := hw
  refine ⟨latticeMeshExact c seq w (latticeSignBits c seq w) snap,
    gridReindex (latticeMeshEquiv c snap)
      (latticeKeptMatrix c seq (latticeBoxEquiv R r) E Z G l u w),
    ?_, ternary, proj, errors, ?_⟩
  · obtain ⟨z, _⟩ := (proj c).2 (fun _ _ _ _ => 0)
    intro h
    exact z.property (congrFun h z.val)
  · intro K d hadm
    obtain ⟨H, Q, t, a, ha, hd, cells, rescale, move⟩ := lift K d hadm
    exact upper hpos H K Q t a d ha hd cells rescale move

end
end Q484.Spectral
