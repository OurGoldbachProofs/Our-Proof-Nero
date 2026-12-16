import Q473Plus.Exact.RealizationGenerators

namespace Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime]

noncomputable def lieAction (t : ℕ) (A : Matrix (Fin n) (Fin n) ℤ_[p]) :
    ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) →+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) where
  toFun z := (fun i => ∑ j, weighted (p : ℤ_[p]) (t/n) (t%n) A i j * z.1 j,
    fun j => -∑ i, weighted (p : ℤ_[p]) (t/n) (t%n) A i j * z.2 i)
  map_zero' := by ext <;> simp
  map_add' := by
    intro x y
    ext <;> simp [mul_add, Finset.sum_add_distrib, add_comm]

theorem lift_plane (first last middle : Fin n)
    (z : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))
    (hz : z ∈ (planeMap first last middle).range.comap (residueReduction p n)) :
    ∃ (a b : ℤ_[p]) (v : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])),
      z = planeMap first last middle (a,b) + p • v := by
  obtain ⟨⟨a,b⟩,h⟩ := hz
  let u := planeMap first last middle ((a.val : ℤ_[p]),(b.val : ℤ_[p]))
  have hu : residueReduction p n u = residueReduction p n z := by
    rw [← h]
    apply Prod.ext <;> funext i <;> simp [residueReduction,u,planeMap] <;>
      split_ifs <;> simp
  have hr : residueReduction p n (z-u) = 0 := by rw [map_sub,hu,sub_self]
  have div (x : ℤ_[p]) (e : PadicInt.toZMod x = 0) : (p : ℤ_[p]) ∣ x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at e
    exact e
  choose x hx using fun i : Fin n => div ((z-u).1 i) (congrFun (congrArg Prod.fst hr) i)
  choose y hy using fun j : Fin n => div ((z-u).2 j) (congrFun (congrArg Prod.snd hr) j)
  have eq : z - u = p • (x,y) := by
    apply Prod.ext
    · funext i
      simpa [nsmul_eq_mul] using hx i
    · funext j
      simpa [nsmul_eq_mul] using hy j
  exact ⟨a.val,b.val,(x,y),by rw [← eq]; change z = u + (z-u); abel⟩

theorem weighted_scalar (t : ℕ) (A : Matrix (Fin n) (Fin n) ℤ_[p]) (a : ℤ_[p]) :
    weighted (p : ℤ_[p]) (t/n) (t%n) (a • A) =
      a • weighted (p : ℤ_[p]) (t/n) (t%n) A := by
  ext
  simp [weighted]
  ring

theorem lie_plane (t : ℕ) (A : Matrix (Fin n) (Fin n) ℤ_[p])
    (first last middle : Fin n) (a b : ℤ_[p]) :
    lieAction t A (planeMap first last middle (a,b)) =
      (fun i => weighted (p : ℤ_[p]) (t/n) (t%n) (a • A) i last +
        weighted (p : ℤ_[p]) (t/n) (t%n) (b • A) i middle,
        fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) (a • A) first j) := by
  rw [weighted_scalar,weighted_scalar]
  apply Prod.ext <;> funext i <;>
    simp [lieAction,planeMap,mul_add,Finset.sum_add_distrib,mul_ite] <;> ring

theorem lie_image_le (t : ℕ) (hs : 0 < t % n)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle ≠ first) (hm' : middle ≠ last)
    (A : Matrix (Fin n) (Fin n) ℤ_[p]) (ha : (weighted (p : ℤ_[p]) (t/n) (t%n) A).trace = 0)
    (z : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))
    (hz : z ∈ (planeMap first last middle).range.comap (residueReduction p n)) :
    generatorImage t first last middle (lieAction t A z) := by
  obtain ⟨a,b,v,rfl⟩ := lift_plane first last middle z hz
  have hv : lieAction t A v ∈ (coordinateScale p n t).range := action_bound t A v.1 v.2
  obtain ⟨C,E,hC,hE,eq⟩ := (standard_action t hs first last middle hf hl hm hm' _).mp hv
  refine ⟨a • A,b • A,C,E,?_,?_,hC,hE,?_⟩
  · rw [weighted_scalar, Matrix.trace_smul, ha, smul_zero]
  · rw [weighted_scalar, Matrix.trace_smul, ha, smul_zero]
  · rw [map_add,map_nsmul,eq,lie_plane]

end Q473Plus.Exact.Words
