import Q484.ChartPhysical.SignedBasis
import Q484.ChartPhysical.SignedCorrected
import Q484.MixedFull.RestoreBox

namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.FourierCut Q484.TraceNext
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {d N J : ℕ} [NeZero N]
local notation "X" => JetIndex d J × G
local notation "Y" => JetIndex d J × (Fin d → Fin N)

theorem paperOrderBasis (point : G → Fin d → ℝ) (χ : G → G →* ℂˣ)
    (q : G → Fin d → ZMod N) (hq : Function.Bijective q) (hχ : Function.Injective χ)
    (hphase : ∀ x : X, ∀ g, (χ x.2 g : ℂ) = realPhase (point g) (singleFreq q x))
    (M D : Matrix (Fin d) (Fin d) ℂ) (hDM : D * M = 1)
    (U : Matrix Y X ℂ) :
    let V := signedColumns J point (symbolDirections M)
      (frequency (N := N) (fun i : JetIndex d J => i.val))
    let t := (Equiv.ofBijective q hq).trans (Equiv.piCongrRight fun _ => Q484.Readout.gridResidueEquiv N)
    let b := Equiv.prodCongr (Equiv.refl (JetIndex d J)) t.symm
    let P := simplexSampleU (RingHom.id ℂ) χ J M q
    let Q := simplexSampleD (RingHom.id ℂ) χ J D q
    U * V = 1 → P * Q = 1 ∧ V = P.submatrix id b ∧ U = Q.submatrix b id := by
  intro V t b P Q hUV
  let p := b.symm
  let e := fun x : X => (x.1, fun j => Q484.Readout.gridResidueEquiv N (q x.2 j))
  have hp : simplexSampleU (RingHom.id ℂ) χ J M q = V.submatrix id p := by
    apply Matrix.ext
    intro i x
    have hf : frequency (fun j : JetIndex d J => j.val) (e x) = singleFreq q x := by
      funext j
      change ((q x.2 j).val : ℤ) + ((N * x.1.val j : ℕ) : ℤ) = _
      simp [singleFreq]
    have hs : complexSymbol (symbolDirections M) axisFrequency (singleFreq q x) =
        simplexNode M (q x.2) x.1 := by
      rw [symbolDirections_mulVec, simplexNode]
      congr 1
      funext j
      simp [singleFreq]
    change (χ x.2 i.2 : ℂ) * multiJetColumn J (simplexNode M (q x.2) x.1) i.1 = V i (e x)
    simp only [V, signedColumns, Matrix.of_apply, hf, hs, hphase x i.2, multiJetColumn, jetCoeff]
  have hi : simplexSampleU (RingHom.id ℂ) χ J M q * simplexSampleD (RingHom.id ℂ) χ J D q = 1 :=
    (multiSample_inverse (simplexP (RingHom.id ℂ) χ) (simplexQ (RingHom.id ℂ) χ)
      (fun g (i : JetIndex d J) => simplexNode M (q g) i)
      (fun g => simplexInverse (simplexInterpolant D (q g)))
      (simplexFourier (RingHom.id ℂ) χ hχ).1 (fun g => simplexInterpolant_inverse M D hDM (q g))).2
  have hv : V = P.submatrix id b := by
    change V = (simplexSampleU (RingHom.id ℂ) χ J M q).submatrix id b
    rw [hp]
    ext i j
    exact (congrArg (V i) (b.symm_apply_apply j)).symm
  have h₁ : V * Q.submatrix b id = 1 := by
    rw [hv, Matrix.submatrix_mul_equiv, show P * Q = 1 from hi]
    rfl
  refine ⟨hi,hv,?_⟩
  calc
    U = U * (V * Q.submatrix b id) := by rw [h₁, Matrix.mul_one]
    _ = Q.submatrix b id := by rw [← Matrix.mul_assoc, hUV, Matrix.one_mul]

theorem paperOrderPair (point : G → Fin d → ℝ) (χ : G → G →* ℂˣ)
    (q : G → Fin d → ZMod N) (hq : Function.Bijective q) (hχ : Function.Injective χ)
    (hphase : ∀ x : X, ∀ g, (χ x.2 g : ℂ) = realPhase (point g) (singleFreq q x))
    (M D : Matrix (Fin d) (Fin d) ℂ) (hDM : D * M = 1)
    {m L H bits R r : ℕ} {a u v : ℝ} (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N)
    (A : Matrix X X ℂ) (U : Matrix Y X ℂ) :
    let V := signedColumns J point (symbolDirections M)
      (frequency (N := N) (fun i : JetIndex d J => i.val))
    U * V = 1 → V * U = 1 → BoxOutput m L H bits R r a u v A U V →
    let e := fun x : X => (x.1, fun j => Q484.Readout.gridResidueEquiv N (q x.2 j))
    let cell := fun x : X => frequencyBox L R (e x)
    (∀ x y, cell x = cell y → ∀ j,
      (singleFreq q x j - singleFreq q y j).natAbs ≤ 3*(L*R^40)) ∧
    ∃ mat F E : Matrix X X ℂ,
      (∀ i j, mat i j ≠ 0 → cell i = cell j) ∧
      (∀ i j, ‖mat i j‖ ≤ (2 * (m : ℝ)^2 + 1)^d * 2^H) ∧
      A - simplexSampleU (RingHom.id ℂ) χ J M q * mat *
        simplexSampleD (RingHom.id ℂ) χ J D q = F + E ∧
      F.rank ≤ 2 * d * Fintype.card Y / R^40 + r ∧
      ∀ i j, ‖E i j‖ ≤ (Fintype.card X : ℝ) * (1 / 2 : ℝ)^bits := by
  intro V hUV _ out e cell
  let t := (Equiv.ofBijective q hq).trans (Equiv.piCongrRight fun _ => Q484.Readout.gridResidueEquiv N)
  let b := Equiv.prodCongr (Equiv.refl (JetIndex d J)) t.symm
  obtain ⟨hi,hv,hu⟩ := paperOrderBasis point χ q hq hχ hphase M D hDM U hUV
  obtain ⟨E,B,C,he,hdiag,hc,he',_,hb,_⟩ := out
  change V = (simplexSampleU (RingHom.id ℂ) χ J M q).submatrix id b at hv
  rw [hu, hv] at he
  obtain ⟨F,hf,hf'⟩ := Q484.Mixed.restore_box b A E _ _ B C hi he
  exact ⟨Q484.Mixed.box_diameter q t (fun _ _ => rfl) hl hr hn,
    B.submatrix b.symm b.symm,F,E,
    fun i j hij => Classical.byContradiction fun h => hij (hdiag (b.symm i) (b.symm j) h),
    fun i j => (Q484.Mixed.operator_entry B (b.symm i) (b.symm j)).trans hb,hf,hf'.trans hc,
    fun i j => (Q484.Mixed.operator_entry E i j).trans he'⟩

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.paperOrderBasis
#print axioms Q484.ChartPhysical.paperOrderPair
