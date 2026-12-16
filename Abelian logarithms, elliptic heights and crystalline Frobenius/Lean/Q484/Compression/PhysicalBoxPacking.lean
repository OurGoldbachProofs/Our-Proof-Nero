import Q484.Compression.PhysicalPaperPacking
import Q484.Compression.PhysicalJetBudget
import Q484.Stopping.NodeCoordinates
import Q484.MovingCompare.OrbitRegisterCard

namespace Q484.Criterion
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Real Filter
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 1100


private theorem physical_register_equiv {k slots N : ℕ} {W₂ W₃ J : Type}
    [Fintype W₂] [Fintype W₃] [Fintype J]
    (hw : Fintype.card W₃ * N^slots = Fintype.card W₂ * N^k) :
    Nonempty (((Fin k → Fin N) × (W₂ × J)) ≃ Fin (Fintype.card (J × (W₃ × (Fin slots → Fin N))))) := by
  refine ⟨Fintype.equivFinOfCardEq ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hw]
  ring

theorem physical_box_packing {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ j in atTop,
    let m := seq j
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let U := auxU k m
    let V := U*((waveIndices (gridY m)).card+1)
    let s := gridS k m
    let J₀ := m * ⌈smoothR m⌉₊^(k+65)
    let P := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
    let full := collapsedFull P (Fin k → Fin B)
    let total := d^k*full.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty (Fin B)],
    let W₀ := (Fin k × Fin B → JetIndex d J₀)
    let Y := JetIndex (fullᶜ).card (jetOrder m) × (((P → ZMod N) × W₀) × (Fin slots → Fin N))
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N s)
    let T := log D + log H + 1 + 7*log 2 + 600*log U
    let r := ⌈exp T⌉₊
    let a := uniformActive (N^total) r V
    0 < H → N^total * H ≤ 2^(U/2) →
    0 < r ∧ (r:ℝ) ≤ 2*exp T ∧ exp T ≤ (deg j:ℝ)^(((1/2:ℝ)/4)*full.card) ∧
    r*V^1000 ≤ N^total ∧ a*r*H ≤ 2^U := by
  let c := k*(Fintype.card (Fin d)+1)^k + (2*d)*k + k*k*Fintype.card (Fin d)
  have hk' : 0 < k := by omega
  have hb : 0 < d^k := by positivity
  filter_upwards [physical_paper_packing scale hk hb c,
    physical_jet_budget scale (d := d) (c := c) (Fin d) hk le_rfl,
    node_coordinates scale hk' hb (a := 1) (C := 1) (E := 1) (T₀ := 3)
      zero_lt_one le_rfl (by norm_num) le_rfl, node_floor scale hk'] with j pack budget coords floor
  intro m B N U V s J₀ P full total slots nz nb W₀ Y H D T r a hH hx
  let W₃ := (P → ZMod N) × W₀
  let W₂ := (P → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
  have hB : 0 < B := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α := Fin B))
  have hslots : k ≤ slots := Nat.le_mul_of_pos_right _ (Nat.mul_pos hB hd)
  have hw : Fintype.card W₃ * N^slots = Fintype.card W₂ * N^k :=
    orbit_register_width hslots N (P → ZMod N) W₀
  have hw₀ : Fintype.card W₃ * N^(k*(B*Fintype.card (Fin d))) = Fintype.card W₂ * N^k := by
    rw [Fintype.card_fin]
    exact hw
  obtain ⟨hf,ht,hW⟩ := budget (W₂ := W₂) (W₃ := W₃) rfl hw₀
  change full.card = B^k at hf
  have ht₀ : (fullᶜ).card ≤ c*((1+B)^k-full.card) := by
    simpa only [Finset.card_compl] using ht
  change Fintype.card W₂ ≤ m^(c*((1+B)^k-full.card)) at hW
  simp only [hf] at ht₀ hW
  have htotal : total = d^k*B^k := by exact congrArg (fun n => d^k*n) hf
  obtain ⟨idx⟩ := physical_register_equiv (J := JetIndex (fullᶜ).card (jetOrder m)) hw
  obtain ⟨_,_,_,_,hs,hpos,_⟩ := coords
  change d^k*B^k*s+1 ≤ U at hs
  change 0 < d^k*B^k*s at hpos
  have hu : 1 ≤ U := (Nat.succ_le_succ (Nat.zero_le _)).trans hs
  have hq : 0 < N / 2^s := by
    have h := floor 1 hu
    change 2^s*1*2*U^300 ≤ 2^s*(N/2^s) at h
    exact Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at h; exact (not_lt.mpr h) (by positivity))
  have hD : 0 < D := by
    simp only [D, sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_pos hH (pow_pos hq _)
  have hspos : 0 < s := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hpos; exact lt_irrefl _ hpos)
  have htU : d^k*B^k ≤ U := (Nat.le_mul_of_pos_right _ hspos).trans (Nat.le_of_succ_le hs)
  have data : Fin D ≃ sliceData H (d^k*B^k) N s := by
    rw [← htotal]
    exact (Fintype.equivFin _).symm
  have hx' : N^(d^k*B^k)*H ≤ 2^(U/2) := by rw [← htotal]; exact hx
  obtain ⟨hr, hrT, hT, hsize, ha, _⟩ := pack (Core := Y) idx ht₀ hW hH data hD rfl hx' htU hs
  refine ⟨hr,hrT,?_,?_,?_⟩
  · simp only [hf]
    exact hT
  · rw [htotal]; exact hsize
  · unfold a
    rw [htotal]
    exact ha
end Q484.Criterion






