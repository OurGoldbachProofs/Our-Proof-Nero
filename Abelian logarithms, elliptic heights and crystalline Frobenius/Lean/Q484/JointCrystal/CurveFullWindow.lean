import Q484.JointCrystal.CurveInitialFrame
import Q484.JointCrystal.CurveTailScale

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

def CurveFullWindowInput (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U : Matrix (Fin 2) (Fin 2) ℂ) (x : Col I J → ℂ) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex I J ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    let k := 2 * degreeBound p
    let d := Fintype.card (FrameWord I J k)
    let w := tensorPower k x
    let e : FrameWord I J k := fun _ => .scalar
    let G := symmetryForms (Col I J) k
    ∃ (k₀ l b : ℕ), 0 < k₀ ∧ l.Prime ∧ 0 < b ∧
      ∀ (j q : ℕ → ℕ) (S : ℕ → Finset ℕ),
        Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop →
        Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, DenseSelectedAt e w G k₀ l b d r (j r) (q r) (S r)) →
        (∀ᶠ r in atTop, S r = Q484.Main.primeWindowSet (window b r (j r))) →
        Tendsto (fun r => window b r (j r)) atTop atTop →
        (∀ᶠ r in atTop, ∀ l ∈ S r, window b r (j r) ≤ l) →
        let N := fun r => (Q484.Main.sampledIndex
          (stageSystem w G d (level b d) (cutoff b) r (j r)) (S r) (q r))^k₀
        ∀ [∀ r, ∀ t : ↥(S r), Fact t.val.Prime] [∀ r, NeZero (N r)],
        (∀ r, ∀ t : ↥(S r), t.val ∣ N r) →
        Nonempty (CurveNodeModels e₀ e w G k₀ b d j q S) ∧
        ∃ D : ℕ, ∀ᶠ r in atTop,
          let F := stageSystem w G d (level b d) (cutoff b) r (j r)
          let m := Q484.Main.sampledIndex F (S r) (q r)
          ∃ y : Node I J (m^D), (∀ i, (y i).val = a i) ∧
          ∃ (c : Node I J (m^D) → Cross I J ℂ) (c₀ z : Cross I J K),
            Nonempty (Arithmetic (equationSpace ℂ F) (frameForm (coeff p))
              (physicalJet k U c (gridValue p) y) m
              (receivingJet p mp B c₀ z y =
                Q484.Readout.pureCoordinates k (jetDirection I J K)))

theorem CurveFullWindowInput.scale {e₀ : ℤ} {mp : MarkIndex I J → K}
    {B : Matrix (Fin 2) (Fin 2) K} {U V : Matrix (Fin 2) (Fin 2) ℂ} {x : Col I J → ℂ}
    (data : CurveFullWindowInput e₀ mp B U x) (hu : U.det ≠ 0)
    (hx : ∀ t, pureColumn t → x t = unmarkedColumns V U t) :
    CurveScaleInput e₀ mp B U x := by
  intro p a ha k d w
  obtain ⟨k₀,l,b,hk,hl,hb,models⟩ := data p a ha
  refine ⟨fun _ => .scalar, symmetryForms (Col I J) k, k₀,l,b,1,
    fun r j => Q484.Main.primeWindowSet (window b r j), ?_,
    fun _ hf i => Q484.Main.symmetric_form_bound hf i, curve_symmetry_zero k x,
    hk,hl,hb,one_pos,le_rfl,?_,models⟩
  · change tensorPower k x (fun _ => .scalar) ≠ 0
    rw [curve_scalar_tensor k U V x hx]
    exact pow_ne_zero k hu
  · exact Eventually.of_forall fun r j _ => ⟨fun _ h => h, by simp only [one_mul, le_refl]⟩

theorem physical_of_curveFullWindow (e₀ : ℤ) (mp : MarkIndex I J → K)
    (B : Matrix (Fin 2) (Fin 2) K) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ mp B U (rawFrame U D m)) : PhysicalByDegree mp B U :=
  physical_of_curveScale e₀ mp B U (U * D) _ (by rw [Matrix.det_mul, hd, mul_one])
    hu (curve_rawFrame_pure U D m) (data.scale hu (curve_rawFrame_pure U D m))

/-- A fixed finite set of excluded primes eventually misses the entire chosen pool. -/
theorem curve_pool_avoids {S : ℕ → Finset ℕ} {y : ℕ → ℕ}
    (hy : Tendsto y atTop atTop) (lower : ∀ᶠ r in atTop, ∀ l ∈ S r, y r ≤ l)
    (bad : Finset ℕ) : ∀ᶠ r in atTop, Disjoint (S r) bad := by
  filter_upwards [lower,hy.eventually (eventually_gt_atTop (bad.sup id))] with r h hr
  refine Finset.disjoint_left.mpr fun l hl hb => ?_
  exact (not_lt_of_ge (Finset.le_sup (f := id) hb)) (hr.trans_le (h l hl))

end Q484.JointCrystal

