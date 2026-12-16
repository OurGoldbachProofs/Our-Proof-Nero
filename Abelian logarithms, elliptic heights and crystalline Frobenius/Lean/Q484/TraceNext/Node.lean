import Q484.TraceNext.Rectangular
import Q484.TraceNext.GridShape
import Q484.TraceNext.RealGridShape
import Q484.TraceNext.ChainCap
import Q484.TraceNext.OrdinaryCard
import Q484.TraceNext.StrongFactor
import Q484.TraceFull.AsymExtras

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Q484.Smooth Q484.TraceFull Q484.ExtensionsFull Q484.Compression Real
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def Node (b k len level : ℕ) (D : ℝ) (η β E Q W x y z : ℝ)
    {H m N s : ℕ} (sample : SliceArray H m N s ℂ) : Prop :=
  let R := smoothR level
  let B := (2:ℝ)^(Q*R^E)
  ∃ L : LocalChain H m N s (auxU k level) len B ((2:ℝ)^(level^10)) R W
    (B*(x+y)+z) sample,
    letI := L.fa
    letI := L.fr
    letI := L.fh
    RealGridShape b level D k H m N s (Fintype.card L.A) (Fintype.card L.Rep)
      (Fintype.card L.Core) η β

def Compressed (U level : ℕ) (slack fraction gain tolerance : ℝ)
    {H m N s : ℕ} (sample : SliceArray H m N s ℂ) : Prop :=
  ∃ C I A ρ : ℕ, (0 < A ∧ 0 < I ∧ 0 < C ∧
    logb 2 ((A:ℝ)*I*C) ≤ ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H m N s)) + slack ∧
    gain ≤ (((m*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 C) / logb 2 U ∧
    (ρ:ℝ) / ((A:ℝ)*I*C) ≤ fraction) ∧
    RawModel (Fin C) (Fin I) H m N s A ρ ((2:ℝ)^(level^11)) tolerance sample ∧
    ∃ Y : SliceArray H m N s ℂ,
      Real.sqrt (∑ a : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s,
        ‖sample (a.1,a.2.1) a.2.2 - Y (a.1,a.2.1) a.2.2‖^2) ≤ tolerance ∧
      RawModel (Fin C) (Fin I) H m N s A ρ ((2:ℝ)^(level^11)) 0 Y

theorem Compressed.entry {U level : ℕ} {slack fraction gain tolerance : ℝ}
    {H m N s : ℕ} {sample : SliceArray H m N s ℂ}
    (h : Compressed U level slack fraction gain tolerance sample) :
    ∃ C I A ρ : ℕ, (0 < A ∧ 0 < I ∧ 0 < C ∧
      logb 2 ((A:ℝ)*I*C) ≤ ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H m N s)) + slack ∧
      gain ≤ (((m*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 C) / logb 2 U ∧
      (ρ:ℝ) / ((A:ℝ)*I*C) ≤ fraction) ∧
      RawModel (Fin C) (Fin I) H m N s A ρ ((2:ℝ)^(level^11)) tolerance sample := by
  obtain ⟨C,I,A,ρ,shape,raw,_⟩ := h
  exact ⟨C,I,A,ρ,shape,raw⟩

theorem compressNode {b k len level : ℕ} {D : ℝ} {η β E Q W x y z slack gain tolerance : ℝ}
    {H m N s : ℕ} {sample : SliceArray H m N s ℂ}
    (node : Node b k len level D η β E Q W x y z sample)
    (hl : 10 ≤ level) (hq : 0 ≤ Q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 < W) (hwR : 12*W ≤ smoothR level) (hr : 2 ≤ smoothR level)
    (hkr : (len:ℝ) ≤ smoothR level) (hU : 40 ≤ auxU k level)
    (hd : 0 < Fintype.card (sliceData H m N s))
    (hwidth : ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H m N s)) ≤ (auxU k level:ℝ)/2)
    (shape : ∀ A I C : ℕ, RealGridShape b level D k H m N s A I C η β →
      0 < A ∧ 0 < I ∧ 0 < C ∧
      logb 2 ((A:ℝ)*I*C) ≤ ((m*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H m N s)) + slack ∧
      gain ≤ (((m*s:ℕ):ℝ) - logb 2 A - 2 * logb 2 C) / logb 2 (auxU k level))
    (scale :
      let R := smoothR level
      let U := auxU k level
      let B := (2:ℝ)^(Q*R^E)
      max 4 (3*R) ≤ B ∧ (2:ℝ)^(5*U) ≤ B ∧ (U:ℝ)+1 ≤ B ∧ len ≤ U ∧
      B^((2*len+7)*(U+3)) ≤ (2:ℝ)^(Q*R^(E+2)) ∧
      B^((2*len+7)*(U+3)) ≤ (2:ℝ)^(level ^ 10))
    (loss : (x+y+z)*(2:ℝ)^(Q*(smoothR level)^(E+3)) ≤ tolerance) :
    Compressed (auxU k level) level slack W⁻¹ gain tolerance sample := by
  obtain ⟨L,hshape⟩ := node
  letI := L.fa
  letI := L.fr
  letI := L.fh
  obtain ⟨ha,hi,hc,hvol,hgap⟩ := shape _ _ _ hshape
  obtain ⟨hb,hcard,hu,hk,hloss,hcap⟩ := scale
  obtain ⟨hn,hd',_⟩ := widthExtras hwidth hd hU
  have ht := factorTransfer hr hq hx hy hz loss
  have h := rectangular L ((by norm_num : (2:ℝ) ≤ 4).trans ((le_max_left _ _).trans hb))
    (by positivity) hn hk hu ((entryCard hn hd').trans hcard) (by linarith only [hr])
    ((le_max_right _ _).trans hb) hkr hw hwR _ tolerance hloss hcap ht
  obtain ⟨V,frob,exactModel,raw⟩ := h
  refine ⟨_,_,_,_,⟨ha,hi,hc,hvol,hgap,?_⟩,raw_cap_mono (cap10 level hl) raw,
    _,?_,raw_cap_mono (cap10 level hl) exactModel⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    have bound := width_rank_fraction L.Core L.A L.Rep hw
    rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul] at bound ⊢
    exact bound.trans_eq (by ring)
  · letI := L.fx
    letI := L.dx
    have e (a : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) :
        sample (a.1,a.2.1) a.2.2 =
        slice (fun t => station L.Z (L.terms t) + L.corr t) word L.out L.input a := by
      have e' := congrArg (fun T : SliceArray H m N s ℂ => T (a.1,a.2.1) a.2.2) L.read
      simpa only [sliceMatrix, Matrix.of_apply, slice, Matrix.mul_assoc] using e'
    simp only [e, sliceMatrix, Matrix.of_apply, slice, Matrix.mul_assoc] at frob ⊢
    exact frob

#print axioms compressNode
end Q484.TraceNext
