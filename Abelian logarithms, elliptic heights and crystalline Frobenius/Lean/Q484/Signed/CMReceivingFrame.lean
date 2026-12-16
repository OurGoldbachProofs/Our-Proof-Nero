import Q484.Signed.CMActualRatio
import Q484.HeightGrid.Shear

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Crystal
noncomputable section
variable {I K : Type} [Field K] [LinearOrder I]

def cmCentralValue (g : Kˣ →* Multiplicative K) (S : K → K)
    (q t d : I → K) (D : PairIndex I → K) (b : K) (e : PairIndex I) : K :=
  bernardiUpperLog g (D e * S (q e.val.1) * S (q e.val.2) /
    (d e.val.1 * d e.val.2 * S (q e.val.1 + q e.val.2))) +
    t e.val.1 * q e.val.2 + b * q e.val.1 * q e.val.2

def cmReceivingFrame (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi s d : I → K) (D : PairIndex I → K) (b : K) :
    MarkParam I (PairIndex I) → K :=
  let t := fun i => chi i - 1 / s i
  Sum.elim (Sum.elim (fun i => if i.2 = 0 then q i.1 else t i.1)
    (cmCentralValue g S q t d D b)) chi

theorem cm_central_value_block {B : Type} {ι A : B → Type}
    [LinearOrder (Σ i, ι i)] [∀ i, AddCommGroup (A i)]
    (g : Kˣ →* Multiplicative K) (S : K → K) (m : ℕ)
    (v : ∀ i, ι i → A i) (q : ∀ i, A i →+ K)
    (l : B → K) (t : (Σ i, ι i) → K) (d : ∀ i, A i → K)
    (D : PairIndex (Σ i, ι i) → K) (b : K)
    (same : ∀ i (a c : ι i), D ((pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)) =
      d i (v i a + v i c)) :
    let Q := fun a : Σ i, ι i => (m : K) * (l a.1 * q a.1 (v a.1 a.2))
    let z := cmCentralValue g S Q t (fun a => d a.1 (v a.1 a.2)) D b
    ∀ i (a c : ι i),
      let e := (pairIndexEquiv (Σ i, ι i)).symm s(⟨i,a⟩,⟨i,c⟩)
      let T := fun w => S (l i * q i (m • w))
      bernardiUpperLog g (d i (v i a + v i c) * T (v i a) * T (v i c) /
        (d i (v i a) * d i (v i c) * T (v i a + v i c))) =
        z e - t e.val.1 * Q e.val.2 - b * Q e.val.1 * Q e.val.2 := by
  intro Q z i a c e T
  have he : s(e.val.1,e.val.2) = s(⟨i,a⟩,⟨i,c⟩) :=
    (pairIndexEquiv (Σ i, ι i)).apply_symm_apply _
  have hD : D e = d i (v i a + v i c) := same i a c
  have hQ (k : ι i) : T (v i k) = S (Q ⟨i,k⟩) := by
    dsimp only [T,Q]
    rw [map_nsmul,nsmul_eq_mul,mul_left_comm]
  have hsum : T (v i a + v i c) = S (Q ⟨i,a⟩ + Q ⟨i,c⟩) := by
    dsimp only [T,Q]
    rw [map_nsmul,nsmul_eq_mul,map_add,mul_left_comm,mul_add,mul_add]
  dsimp only [z,cmCentralValue]
  rw [add_sub_right_comm,add_sub_cancel_right,add_sub_cancel_right,hD,hQ,hQ,hsum]
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,mul_right_comm (d i (v i a + v i c)),mul_comm (d i (v i a)),
      add_comm (Q ⟨i,a⟩)]

end
end Q484.Signed
