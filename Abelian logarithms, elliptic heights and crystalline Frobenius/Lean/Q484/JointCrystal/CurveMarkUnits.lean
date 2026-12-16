import Q484.JointCrystal.CurveUniformGraph

open NumberField MvPolynomial
namespace Q484.JointCrystal

theorem curve_mark_units {K J : Type} [Field K] [NumberField K] [Finite J]
    (mark : J → Kˣ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (w : Ideal (𝓞 F)) [w.IsMaximal] [w.LiesOver v],
          ∀ j : J, ∃ u : (Localization.AtPrime w)ˣ,
            algebraMap K F (mark j : K) = curveFrameInclusion w u := by
  let P : J × Bool → MvPolynomial Unit K := fun j =>
    C (if j.2 then (mark j.1 : K) else (↑(mark j.1)⁻¹ : K))
  obtain ⟨S,hS,good⟩ := curve_uniform_graph_units P
  refine ⟨S,hS,?_⟩
  intro q hq hn v hv hvq F hF nF aF w hw hwv j
  have h := good q hq hn v hv hvq F w (fun _ => 0) (j,true) (j,false)
  have e : algebraMap K F (mark j : K) * algebraMap K F (↑(mark j)⁻¹ : K) = 1 := by
    rw [← map_mul,Units.mul_inv,map_one]
  simpa [P,e] using h

end Q484.JointCrystal
