import Q484.Curve.GenericLocalOrder
namespace Q484.Curve
open Module Filter Topology
universe u
variable {F ι : Type*} {K L : Type u} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 1200000 in
theorem generic_matrix_simple_order [Fintype ι] [IsAlgClosed F] [CharZero K]
    (V : Submodule L E) (f : L → E) (hf : AnalyticAt L f 0) (hzero : f 0 ∈ V)
    (proper : V ≠ ⊤) (a r : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (B : ι → Type*) (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (rows : ∀ y, y ∈ V ↔ ∀ j b, R j b y ∈ Submodule.span L (Set.range fun k => M j k))
    (A : ∀ j, B j → (Fin (a j) → F) →ₗ[F] K)
    (hinj : ∀ j b, Function.Injective (A j b))
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (ω : L → L) (ev : L → K → L) (v : L) (hn : ω 0 ≠ 0)
    (hω : HasDerivAt ω v 0) (hev : ∀ y, ev 0 y = algebraMap K L y)
    (hw : deriv (fun z => ev z t) 0 ≠ 0)
    (hd : ∀ y, DifferentiableAt L (fun z => ev z y) 0)
    (hc : ∀ b : F, (fun z => ev z (algebraMap F K b)) =ᶠ[𝓝 0]
      fun _ => algebraMap F L b)
    (ha' : ∀ x y, (fun z => ev z (x + y)) =ᶠ[𝓝 0] fun z => ev z x + ev z y)
    (hm : ∀ x y, (fun z => ev z (x * y)) =ᶠ[𝓝 0] fun z => ev z x * ev z y)
    (he : ∀ j b p, (fun z => R j b (deriv f z) p) =ᶠ[𝓝 0]
      fun z => ω z * ev z (A j b (Pi.single p 1)))
    (b₀ : ∀ j, B j)
    (n d m g rank : ℕ) (ha : ∀ j, a j = d * n) (hwidth : ∀ j, r j = m * n)
    (hg : g = Fintype.card ι * n * (d * n))
    (hrank : rank = Fintype.card ι * n * (m * n)) (hgap : rank + 2 ≤ g) :
    ExactIntegralOrder V (localIntegralTaylor f) 1 := by
  classical
  have hlt : m * n < d * n := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (Fintype.card ι * n) h
    omega
  apply (generic_matrix_local_order V f hf hzero proper a r e M generic hk B R rows A hinj
    D t ht ω ev v hn hω hev hw hd hc ha' hm he).2
  let s := fun j => finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1)))
  have hs : ∀ j, 1 ≤ s j := by
    intro j
    let p : Fin (a j) := ⟨0, by rw [ha]; omega⟩
    let w : curveStack (e j) (fun b p => A j b (Pi.single p 1)) :=
      ⟨fun q => A j (b₀ j) (Pi.single (e j q) 1), Submodule.subset_span ⟨b₀ j, rfl⟩⟩
    have hw : w ≠ 0 := by
      intro hw
      have hz : A j (b₀ j) (Pi.single p 1) = A j (b₀ j) 0 := by
        rw [map_zero]
        have he := congrArg (fun z : curveStack (e j) (fun b p => A j b (Pi.single p 1)) =>
          z.val ((e j).symm p)) hw
        simpa [w] using he
      simpa using congrFun (hinj j (b₀ j) hz) p
    letI := nontrivial_of_ne w 0 hw
    exact Module.finrank_pos
  change 2 ≤ ∑ j, s j * (a j - r j)
  simp only [ha, hwidth]
  exact hits_simple_threshold n d m g rank s hg hrank hgap hs

end Q484.Curve


