import Q484.Tensor.ProbeLimit
import Q484.Tensor.ProbeWire

namespace Q484.Tensor
open Filter Topology
open scoped Classical
noncomputable section

variable {X : Type} {I : Type*}

/-- At stage (F,n), keep the tensor support and the basepoint in the domain. -/
def probeDomain (s : Finset X) (o : X) (i : ProbeStage X) :=
  insert o (s ∪ i.1)

theorem probeDomain_base (s : Finset X) (o : X) (i : ProbeStage X) :
    insert o s ⊆ probeDomain s o i := by
  intro x hx
  simp only [probeDomain, Finset.mem_insert, Finset.mem_union] at *
  tauto

/-- The scalar consequence of ATG Proposition 3.3 on isometric limiting flats.
The limit is taken in the ordinary logarithmic coordinate of one fixed tensor. -/
def probeFlatLimit (s : Finset X) (o : X) (d : X → X → ℝ)
    (admissible : Finset X → I → Prop) (m : I → X → X → ℝ)
    (value : I → ℝ) (b : ℝ) : Prop :=
  ∀ f : ProbeStage X → I, (∀ i, admissible (probeDomain s o i) (f i)) →
    ∀ U : Ultrafilter (ProbeStage X), (U : Filter (ProbeStage X)) ≤ atTop →
    (∀ x y, Tendsto (fun i => m (f i) x y) (U : Filter (ProbeStage X)) (𝓝 (d x y))) →
    ∃ L : ℝ, Tendsto (fun i => value (f i)) (U : Filter (ProbeStage X)) (𝓝 L) ∧ L ≤ b

/-- Finite wire test, with no separability hypothesis on the flat. -/
theorem probe_test (s : Finset X) (o : X) (d : X → X → ℝ)
    (admissible : Finset X → I → Prop) (m : I → X → X → ℝ)
    (value : I → ℝ) (C b b' : ℝ) (hb : b < b')
    (short : ∀ t f, admissible t f → ∀ x ∈ t, ∀ y ∈ t, m f x y ≤ d x y)
    (coarse : ∀ t, insert o s ⊆ t → ∀ f, admissible t f → value f ≤ C)
    (flat : probeFlatLimit s o d admissible m value b) :
    ∃ (t : Finset X) (n : ℕ), insert o s ⊆ t ∧
      ∀ f, admissible t f → value f + probeWeight t n (m f) ≤ b' + probeWeight t n d := by
  by_contra h
  have fail (i : ProbeStage X) : ∃ f, admissible (probeDomain s o i) f ∧
      b' + probeWeight (probeDomain s o i) i.2 d <
        value f + probeWeight (probeDomain s o i) i.2 (m f) := by
    by_contra! hh
    exact h ⟨_,i.2,probeDomain_base s o i,hh⟩
  choose f hf bad using fail
  have loss (i : ProbeStage X) := probe_gap (probeDomain s o i) i.2 d (m (f i))
    (short _ _ (hf i))
  have bound (i : ProbeStage X) (x y : X) (hx : x ∈ i.1) (hy : y ∈ i.1) :
      0 ≤ d x y - m (f i) x y ∧ (i.2:ℝ) * (d x y - m (f i) x y) ≤ C - b' := by
    have hx' : x ∈ probeDomain s o i := by simp [probeDomain, hx]
    have hy' : y ∈ probeDomain s o i := by simp [probeDomain, hy]
    exact ⟨sub_nonneg.mpr (short _ _ (hf i) x hx' y hy'), ((loss i).2 x hx' y hy').trans
      (by linarith only [bad i, coarse _ (probeDomain_base s o i) _ (hf i)])⟩
  let U := Ultrafilter.of (atTop : Filter (ProbeStage X))
  have hu : (U : Filter (ProbeStage X)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨L,hL,hbL⟩ := flat f hf U hu (fun x y =>
    (probe_limit d (fun i => m (f i)) (C-b') bound x y).mono_left hu)
  have hle : b' ≤ L := ge_of_tendsto hL (Eventually.of_forall fun i =>
    by linarith only [bad i, (loss i).1])
  exact hb.not_ge (hle.trans hbL)

end
end Q484.Tensor
