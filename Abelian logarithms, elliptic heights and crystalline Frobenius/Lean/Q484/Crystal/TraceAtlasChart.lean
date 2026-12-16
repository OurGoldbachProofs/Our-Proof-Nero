import Q484.Crystal.TraceAtlas
import Q484.Crystal.TraceKernelAction
import Q484.Crystal.TraceGermInvariant
import Q484.Crystal.TraceChartPullback

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine

universe k₀ l₀
set_option maxHeartbeats 900000 in
theorem trace_atlas_chart {k : Type k₀} {L : Type l₀} [Field k] [Field L] [DecidableEq L]
    [Algebra k L] [IsAlgClosed L] [Infinite L]
    (j : L) (K : Subfield L) (sep : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b)
    (T : WeierstrassCurve K) (V W : WeierstrassCurve.Affine L)
    [V.IsElliptic] [W.IsElliptic] [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (hV : V = T.map K.subtype) (A : TraceAtlas V) (B : TraceAtlas W)
    (φ : V.Point →+ W.Point) [Finite φ.ker]
    (rational : ∀ P, φ P = 0 → P ≠ 0 → ∀ b, affineCoords V P b ∈ K)
    (pull : W.FunctionField →ₐ[L] V.FunctionField) (e : V.Point → ℕ) (he : e 0 = 1)
    (ord : ∀ P z, (A.F P (pull z)).order = (e P : ℤ) * (B.F (φ P) z).order) :
    PrimeToPChart.{k₀,l₀,l₀,l₀,l₀} (k := k) j W := by
  let H := Multiplicative φ.ker
  letI : Fintype H := Fintype.ofFinite H
  let kernel : H → V.Point := fun a => (a.toAdd : V.Point)
  have hk (a : H) : φ (kernel a) = 0 := a.toAdd.property
  have full (P : V.Point) (h : φ P = 0) : P ∈ Set.range kernel :=
    ⟨Multiplicative.ofAdd (⟨P,h⟩ : φ.ker),rfl⟩
  have hn (a : H) (ha : a ≠ 1) : kernel a ≠ 0 := by
    intro h
    apply ha
    exact congrArg Multiplicative.ofAdd (show a.toAdd = (0 : φ.ker) from Subtype.ext h)
  obtain ⟨act,comm,sm⟩ := trace_kernel_action A.τ A.zero A.add kernel rfl (fun _ _ => rfl)
  have tr (P : V.Point) (a : H) (z : V.FunctionField) :
      A.F P (a • z) = A.F (P + kernel a) z := by rw [sm,A.translate]
  have inv := trace_germ_invariant V W φ kernel hk full A.F B.F pull e A.regular tr ord
    (traceGenericX W) (traceGenericY W) B.expansion B.ox B.oy
  have hp := trace_generic_nonsingular V
  have shift := trace_kernel_shift K V _ _ hp (A.F 0) A.ox kernel hn
    (fun a ha => rational _ (hk a) (hn a ha)) (fun a _ b => by rw [sm]; exact (A.action _ b).symm)
  exact trace_chart_of_pullback j K sep T V W hV φ kernel hk full A.F B.F pull e he ord tr
    (traceGenericX V) (traceGenericY V) A.affine (traceGenericX W) (traceGenericY W)
    ((equation_iff ..).mp hp.1) ((equation_iff ..).mp (trace_generic_nonsingular W).1)
    (trace_expansion_away V A.F _ _ A.expansion) (trace_expansion_away W B.F _ _ B.expansion)
    A.ox A.oy B.ox B.oy A.param hp shift inv

end Q484.Crystal

