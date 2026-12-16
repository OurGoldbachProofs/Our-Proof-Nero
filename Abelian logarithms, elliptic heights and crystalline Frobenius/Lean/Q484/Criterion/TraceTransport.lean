import Q484.Criterion.TraceData

namespace Q484.Criterion

variable {E I L K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Field K]

/-- Transport the actual comparison along a map carrying the transformed
samples. No equality of the raw coordinate systems is needed. -/
noncomputable def TraceData.transport {fp : K} {W : Submodule ℂ E} {Φ : E →L[ℂ] ℂ}
    {d f : I → ℂ} {Z : I → E} {a : I} {radius : ℝ}
    (D : TraceData fp W Φ d f Z a radius)
    (c g : L → ℂ) (X : L → E) (b : L) (e : I → L)
    (he : ∀ i, transformedSample d f Z a i = transformedSample c g X b (e i)) :
    TraceData fp W Φ c g X b radius where
  F := D.F
  J := D.J
  A := D.A
  fieldF := D.fieldF
  numberF := D.numberF
  finiteJ := D.finiteJ
  Y := D.Y
  rounded := D.rounded
  X := D.X
  j := D.j
  hj := D.hj
  q := D.q
  hq := D.hq
  R := D.R
  frac := D.frac
  congruent := D.congruent
  err := D.err
  s := D.s
  cost := D.cost
  u := D.u
  len := D.len
  C := D.C
  H := D.H
  γ := D.γ
  ε := D.ε
  scale := D.scale
  data := D.data
  ideal := D.ideal
  δ := D.δ
  hstep := D.hstep
  hu := D.hu
  hlen := D.hlen
  hγ := D.hγ
  hdim := D.hdim
  hgap := D.hgap
  hideal := D.hideal
  hslack := D.hslack
  t := D.t
  z := D.z
  B₁ := D.B₁
  B₂ := D.B₂
  overhead := D.overhead
  r := D.r
  tol := D.tol
  m := D.m
  Dhalf := D.Dhalf
  ht := D.ht
  hr := D.hr
  he := D.he
  hm := D.hm
  hD := D.hD
  hq' := D.hq'
  atg := D.atg
  size := D.size
  small := D.small
  budget := D.budget
  interp := by
    intro h y hy hz hnear
    refine D.interp h (y ∘ e) (fun i => hy (e i)) (fun i => hz (e i)) ?_
    intro i
    rw [he]
    exact hnear (e i)

end Q484.Criterion
