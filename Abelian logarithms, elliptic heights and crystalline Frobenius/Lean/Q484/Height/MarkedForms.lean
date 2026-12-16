import Q484.Height.Action
import Q484.Crystal.Frame

namespace Q484.Height

open Q484.Crystal Matrix MvPolynomial

variable {I J K : Type*} [Field K]

/-- Lines 2235–2256. Duplicate the fixed columns and normalize the marked
blocks by −1/n before applying the quadratic coordinates of Crystal.Columns. -/
def markNormalized (fst snd : J → I) (e n : K) (U : Matrix (Fin 2) (Fin 2) K)
    (v : I → K × K) (z : J → K) (u : I → K × K) (c : J → K) : Col I J → K
  | .scalar => U.det
  | .moving a b => U a b
  | .fixed a b => U a b
  | .log i a =>
    let y := markShift n U.det (v i) (u i);
    -(if a = 0 then y.1 else y.2) / n
  | .center j => -markCentral e U.det (z j) (c j) (v (fst j)) (u (snd j)) / n

theorem markOrbit_frame (fst snd : J → I) (e n : K) (U : Matrix (Fin 2) (Fin 2) K)
    (v : I → K × K) (z : J → K) (hn : n ≠ 0) (hU : U.det ≠ 0)
    (m : MarkIndex I J → K) :
    ∃ u c, markNormalized fst snd e n U v z u c = rawFrame U 1 m := by
  let l := fun i : I => U *ᵥ (fun b => m (.inl (i,b)))
  obtain ⟨u,c,hu,hc⟩ := markOrbit fst snd e n U.det hn hU v
    (fun i => (-n*l i 0, -n*l i 1)) z (fun j => -n*m (.inr j))
  refine ⟨u,c,?_⟩
  funext t
  cases t with
  | scalar => rfl
  | fixed => rfl
  | moving a b => simp [markNormalized, rawFrame]
  | center j =>
    simp only [markNormalized, rawFrame, hc]
    apply (div_eq_iff hn).mpr
    ring
  | log i a =>
    fin_cases a <;> simp [markNormalized, rawFrame, hu, l, div_eq_iff hn] <;> ring

/-- A single homogeneous polynomial works simultaneously at all reachable
marked samples. The exponent is supplied by homogeneousReading. -/
theorem marked_orbit_evaluator {F : Type*} [Field F] [Algebra F K]
    (p : MvPolynomial (MarkIndex I J) F) :
    ∃ (k : ℕ) (q : MvPolynomial (Col I J) F), q.IsHomogeneous (2*k) ∧
    ∀ (fst snd : J → I) (e n : K) (U : Matrix (Fin 2) (Fin 2) K)
      (v : I → K × K) (z : J → K), n ≠ 0 → U.det ≠ 0 →
      ∀ m : MarkIndex I J → K, ∃ u c,
        aeval (markNormalized fst snd e n U v z u c) q = U.det ^ k * aeval m p := by
  obtain ⟨k,q,hq,he⟩ := homogeneousReading (K := K)
    (denominator F (ι := I) (κ := J))
    (fun i : MarkIndex I J => numerator F (.inl i))
    (denominator_homogeneous F) (fun i => numerator_homogeneous F (.inl i)) p
  refine ⟨k,q,hq,?_⟩
  intro fst snd e n U v z hn hU m
  obtain ⟨u,c,h⟩ := markOrbit_frame fst snd e n U v z hn hU m
  refine ⟨u,c,?_⟩
  rw [h, he _ m (fun i => frame_num F U 1 m (by simp) (.inl i)), frame_den]

end Q484.Height
