import Q473Plus.Exact.RealizationLocal

namespace Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime]

theorem normalized_scale (t : ℕ) (z : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :
    normalizedReduction p n t ⟨coordinateScale p n t z, ⟨z,rfl⟩⟩ = residueReduction p n z := by
  obtain ⟨v,hv,he⟩ := normalized_apply p n t ⟨coordinateScale p n t z, ⟨z,rfl⟩⟩
  rw [← he,scale_injective p n t hv]

theorem integral_action (t : ℕ) (hn : 0 < n)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (v : (coordinateScale p n t).range) :
    integralImage PadicInt.toZMod (p : ℤ_[p]) (t/n) (t%n) first last middle
      (normalizedReduction p n t v) ↔
    ∃ (A B : Matrix (Fin n) (Fin n) ℤ_[p]) (e : (coordinateScale p n t).range),
      (weighted (p : ℤ_[p]) (t/n) (t%n) A).trace = 0 ∧
      (weighted (p : ℤ_[p]) (t/n) (t%n) B).trace = 0 ∧
      normalizedReduction p n t e = 0 ∧
      v.val = (fun i => weighted (p : ℤ_[p]) (t/n) (t%n) A i last +
        weighted (p : ℤ_[p]) (t/n) (t%n) B i middle,
        fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) A first j) + e.val := by
  constructor
  · rintro ⟨A,B,x,y,hA,hB,hx,hy,he⟩
    let u : (coordinateScale p n t).range := ⟨coordinateScale p n t (x,y), ⟨(x,y),rfl⟩⟩
    have hu : normalizedReduction p n t u = normalizedReduction p n t v :=
      (normalized_scale t (x,y)).trans he
    refine ⟨A,B,v-u,hA,hB,by rw [map_sub,hu,sub_self],?_⟩
    have e : (fun i => weighted (p : ℤ_[p]) (t/n) (t%n) A i last +
        weighted (p : ℤ_[p]) (t/n) (t%n) B i middle,
        fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) A first j) = u.val :=
      Prod.ext (funext hx) (funext hy)
    rw [e]
    change v.val = u.val + (v.val - u.val)
    abel
  · rintro ⟨A,B,e,hA,hB,he,hv⟩
    obtain ⟨x,y,hx,hy,_⟩ := weighted_readout PadicInt.toZMod (p : ℤ_[p])
      (by simp) (t/n) (t%n) (Nat.mod_lt t hn).le first last middle hf hl A B
    let u : (coordinateScale p n t).range := ⟨coordinateScale p n t (x,y), ⟨(x,y),rfl⟩⟩
    have eq : v = u + e := by
      apply Subtype.ext
      exact hv.trans (congrArg (· + e.val)
        (show _ = u.val from Prod.ext (funext hx) (funext hy)))
    refine ⟨A,B,x,y,hA,hB,hx,hy,?_⟩
    rw [eq,map_add,he,add_zero]
    exact (normalized_scale t (x,y)).symm

theorem normalized_kernel (t : ℕ) (e : (coordinateScale p n t).range) :
    normalizedReduction p n t e = 0 ↔
      ∃ u : (coordinateScale p n t).range, e = p • u := by
  constructor
  · intro he
    obtain ⟨z,hz,hr⟩ := normalized_apply p n t e
    rw [he] at hr
    have div (x : ℤ_[p]) (h : PadicInt.toZMod x = 0) : (p : ℤ_[p]) ∣ x := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton] at h
      exact h
    choose x hx using fun i : Fin n => div (z.1 i) (congrFun (congrArg Prod.fst hr) i)
    choose y hy using fun j : Fin n => div (z.2 j) (congrFun (congrArg Prod.snd hr) j)
    have eq : z = p • (x,y) := by
      apply Prod.ext
      · funext i
        simpa [nsmul_eq_mul] using hx i
      · funext j
        simpa [nsmul_eq_mul] using hy j
    refine ⟨⟨coordinateScale p n t (x,y),⟨(x,y),rfl⟩⟩,?_⟩
    apply Subtype.ext
    rw [← hz, eq, map_nsmul]
    rfl
  · rintro ⟨u,rfl⟩
    rw [map_nsmul]
    ext <;> simp [nsmul_eq_mul]

end Q473Plus.Exact.Words
