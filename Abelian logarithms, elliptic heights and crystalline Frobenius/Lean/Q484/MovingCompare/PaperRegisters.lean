import Q484.MovingCompare.PaperParameters
import Q484.MovingCompare.RelabelRegisters
namespace Q484.MovingCompare
open Q484.Compression Q484.Smooth Q484.Scales Q484.Tensor Q484.Stopping Filter Real

theorem eventual_paper_registers {m D : ℕ → ℕ} (scale : PaperScale m D) {d k : ℕ} (hd : 0 < d)
    (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, let L := ⌈(X (m i))^3⌉₊
    let f := L^k
    let b := d^k
    let s := gridS k (m i)
    let H := passiveSize (m i) d k
    0 < f ∧ f ≤ auxU k (m i) ∧ 0 < b*f*s ∧ 0 < H ∧
    H*(m i ^ k)^(b*f) ≤ 2^(auxU k (m i)/2) ∧
    2^s*(b*f)*2*(auxU k (m i))^300 ≤ 2^s*((m i)^k/2^s) ∧
    ∀ [NeZero (m i ^ k)] {G : Type} (S : AddSubgroup ((Fin k → Fin d) → ZMod (m i ^ k)))
      (g : G → (Matrix (Fin d) (Fin d) (ZMod (m i ^ k)))ˣ)
      (direction : Fin d → ℂ) (γ : G), S.index = m i → boxed (m := m i) S g direction (D i) η γ →
    ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ), ∃ z ∈ complexSpace W,
      ‖(WithLp.toLp 2 (fun j : Fin k → Fin d => ∏ r, direction (j r)) :
        EuclideanSpace ℂ (Fin k → Fin d)) - z‖ <
        2 * (2 : ℝ) ^ (-2 * ((m i : ℝ) * (D i : ℝ) ^ (2 * exponent d k))) ∧
    let idx := (relabelGroup (g γ) S ⊔
      (lattice W).toAddSubgroup.map (reduceIntegral (m i ^ k))).index
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      (D i:ℝ) ^ (η + 2 * exponent d k * k * w) * (∏ j, ‖(v j).val‖) ≤ idx ∧
      let q := sideMultiplier (fun j => ‖(v j).val‖) (D i) (2 * exponent d k * k) η
      (∀ j, 0 < q j) ∧ ((∏ j, q j : ℕ) : ℝ) / idx ≤
        (2 : ℝ)^w * exp (-(η/2 * log (D i))) ∧
      (∏ j, q j) * f * 2 * (auxU k (m i))^300 ≤ idx ∧
      (w:ℝ)*log 2 + log f + log 2 + (300:ℕ)*log (auxU k (m i)) ≤ η/2 * log (D i) ∧
      let S' := relabelGroup (g γ) S
      let u := latticeMap (m i ^ k) v
      let T := (S' ⊓ u.range).comap S'.subtype
      m i * Nat.card (S'.comap u) = idx * (m i ^ k)^Fintype.card (Fin w) ∧
      Nat.card (S' ⧸ T) * (idx * (m i ^ k)^w) = (m i ^ k)^b ∧
      (∃ r : ((Fin k → Fin d) → ZMod (m i ^ k)) →+ (Fin w → ZMod (m i ^ k)),
        Function.LeftInverse r u ∧ ∃ e : S ≃ (S' ⧸ T) × (S'.comap u), ∀ x : S,
        r (tensorRelabel k (g γ) x.val) = r (cosetRep T (e x).1).val + (e x).2.val) ∧
      ∀ a : ℕ, (Fin a ≃ sliceData H (b*f) (m i ^ k) s) →
        log a + log H + 1 + 7*log 2 + 600*log (auxU k (m i)) ≤
          (f:ℝ)*(η/2 * log (D i) - w) := by
  filter_upwards [eventual_paper_parameters scale d hk (pow_pos hd k) hη] with i hp
  intro L f b s H
  obtain ⟨hf,hfu,hpos,hh,hsize,hgrid,hevent⟩ := hp
  refine ⟨hf,hfu,hpos,hh,hsize,hgrid,?_⟩
  intro nz G S g direction γ hm he
  obtain ⟨W,z,hz,ha,w,hw,v,hbudget,hq,hq',htile,hlog,hpass⟩ :=
    hevent S g direction γ he
  obtain ⟨hcard,hfreq,hcoord⟩ := relabel_registers (g γ) S hm v
  exact ⟨W,z,hz,ha,w,hw,v,hbudget,hq,hq',htile,hlog,hcard,hfreq,hcoord,hpass⟩

end Q484.MovingCompare
