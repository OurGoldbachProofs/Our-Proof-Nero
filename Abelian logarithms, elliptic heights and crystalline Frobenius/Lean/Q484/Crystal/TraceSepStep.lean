import Q484.Crystal.TraceSepFactor
import Q484.Crystal.TraceOrdinaryKernel
import Q484.Crystal.TraceSurjective

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V S W : WeierstrassCurve.Affine L} [V.IsElliptic] [S.IsElliptic] [W.IsElliptic]

theorem trace_sep_step {p d : ℕ} [Fact p.Prime]
    (ordinary : Nat.card {x : V.Point // p • x = 0} = p)
    (v : TraceSep V S p)
    (h : TraceSep V W d) (hd : p ∣ d) : TraceSep S W (d/p) := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  obtain ⟨B⟩ := trace_atlas S
  obtain ⟨C⟩ := trace_atlas W
  obtain ⟨π,pull,hπ,cardπ,ev,degree⟩ := v.eval A
  obtain ⟨φ,f,hφ,cardφ,ef,df⟩ := h.eval A
  have kill := trace_ordinary_kernel p π φ ordinary cardπ (cardφ.symm ▸ hd)
  rw [← cardπ,← cardφ]
  exact trace_sep_factor A B C π (trace_surjective A B π pull ev) pull ev degree φ kill f ef df

theorem trace_sep_reverse {d : ℕ} (h : TraceSep V W d)
    (mul : ∀ [DecidableEq V.FunctionField] (A : TraceAtlas V),
      ∃ (m : V.Point →+ V.Point) (f : V.FunctionField →ₐ[L] V.FunctionField),
        (∀ P, m P = d • P) ∧ Finite m.ker ∧ Nat.card m.ker = d*d ∧ tracePullEval A m f ∧
        (letI := f.toRingHom.toAlgebra;
          Algebra.IsSeparable V.FunctionField V.FunctionField ∧
          Field.finSepDegree V.FunctionField V.FunctionField = Nat.card m.ker))
    (hd : 0 < d) : TraceSep W V d := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  obtain ⟨B⟩ := trace_atlas W
  obtain ⟨π,pull,hπ,cardπ,ev,degree⟩ := h.eval A
  obtain ⟨m,f,hm,hfin,cardm,ef,df⟩ := mul A
  have kill (P : V.Point) (hp : π P = 0) : m P = 0 := by
    rw [hm,← cardπ]
    have he : Nat.card π.ker • (⟨P,hp⟩ : π.ker) = 0 := card_nsmul_eq_zero'
    have hx := congrArg π.ker.subtype he
    rw [map_nsmul,map_zero] at hx
    exact hx
  have e := trace_sep_factor A B A π (trace_surjective A B π pull ev) pull ev degree m kill f ef df
  rw [cardm,cardπ,Nat.mul_div_cancel _ hd] at e
  exact e

end Q484.Crystal
