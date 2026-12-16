import Q484.Stopping.ModMovement

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ]

/-- Any integral basis of the common kernel remains a basis of its image
modulo p. Dividing an integral solution coordinatewise by p preserves the
equations whenever the resulting vector is integral. -/
theorem reductionBasis (p : ℕ) [Fact p.Prime] (F : Set (κ → ℤ))
    (L : Submodule ℤ (κ → ℤ)) (hL : ∀ x, x ∈ L ↔ ∀ f ∈ F, ∑ k, f k * x k = 0)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) :
    ∃ a : Module.Basis ι (ZMod p) (reducedEquationLattice p F),
      ∀ j k, (a j : κ → ZMod p) k = ((b j : κ → ℤ) k : ZMod p) := by
  classical
  let r : L → reducedEquationLattice p F := fun x =>
    ⟨fun i => (x.val i : ZMod p), x.val, (hL _).mp x.property, rfl⟩
  let a : ι → reducedEquationLattice p F := fun j => r (b j)
  have red (c : ι → ℤ) : r (∑ j, c j • b j) = ∑ j, (c j : ZMod p) • a j := by
    apply Subtype.ext
    funext k
    simp [r, a, Finset.sum_apply]
  have li : LinearIndependent (ZMod p) a := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    choose z hz using fun j => ZMod.intCast_surjective (c j)
    let x : L := ∑ j, z j • b j
    have hx : r x = 0 := by
      unfold x
      rw [red]
      simpa only [hz] using hc
    have hd (k : κ) : (p : ℤ) ∣ x.val k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact congrArg (fun y : reducedEquationLattice p F => y.val k) hx
    choose y hy using hd
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hmem : y ∈ L := by
      apply (hL _).mpr
      intro f hf
      apply mul_left_cancel₀ hp
      rw [mul_zero, Finset.mul_sum, ← (hL _).mp x.property f hf]
      exact Finset.sum_congr rfl fun k _ => by rw [hy k, mul_left_comm]
    have he : x = (p : ℤ) • (⟨y,hmem⟩ : L) := Subtype.ext (funext hy)
    have hi := congrArg (b.coord i) he
    have hi' : b.coord i x = z i := by
      simp [x, map_sum, Module.Basis.coord_apply, Finsupp.single_apply, mul_ite]
    rw [hi', map_smul, smul_eq_mul] at hi
    rw [← hz i, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨_, hi⟩
  have sp : ⊤ ≤ Submodule.span (ZMod p) (Set.range a) := by
    intro x _
    obtain ⟨y,hy,he⟩ := x.property
    let v : L := ⟨y, (hL _).mpr hy⟩
    have eq : r v = x := Subtype.ext he
    rw [← eq]
    have h := red (fun i => b.repr v i)
    rw [b.sum_repr] at h
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  refine ⟨Module.Basis.mk li sp, fun j k => ?_⟩
  rw [Module.Basis.mk_apply]

theorem reductionRank (p : ℕ) [Fact p.Prime] (F : Set (κ → ℤ))
    (L : Submodule ℤ (κ → ℤ)) (hL : ∀ x, x ∈ L ↔ ∀ f ∈ F, ∑ k, f k * x k = 0) :
    Module.finrank (ZMod p) (reducedEquationLattice p F) = Module.finrank ℤ L := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  obtain ⟨a,_⟩ := reductionBasis p F L hL b
  rw [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis b]

end Q484.Stopping

