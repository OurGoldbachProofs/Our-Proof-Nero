import Q473Plus.Exact.RealizationSL

namespace Q473Plus.Exact.Words

open Matrix
variable {n : ℕ} {R : Type*} [CommRing R]

theorem weight_off_bracket (p : R) (t : ℕ) (hn : 3 ≤ n) (hs : 0 < t%n)
    (i j : Fin n) (hij : i ≠ j) (b : R) :
    Matrix.single i j (p ^ cost (t+t) i j * b) ∈
      bracketSpan (matrixBracket R n) (weightSL p n t) := by
  let k := jump t i
  have hik : i ≠ k := jump_ne t hs i
  have splitCost : cost (t+t) i j = cost t i k + cost t k j := jump_split t i j
  rw [splitCost,pow_add,mul_assoc]
  by_cases he : k = j
  · obtain ⟨l,hil,hjl⟩ := third_index hn i j
    rw [he]
    refine Submodule.subset_span ⟨_,weight_single p t i j hij 1,
      _,weight_diagonal p t j l b,?_⟩
    rw [mul_one,map_sub,bracket_off i j j hij,matrixBracket_apply,single_product,single_product]
    simp [hjl,hil.symm]
  · exact Submodule.subset_span ⟨_,weight_single p t i k hik 1,
      _,weight_single p t k j he b,by rw [mul_one,bracket_off i k j hij]⟩

theorem weight_edge_bracket (p : R) (t : ℕ) (hs : 0 < t%n)
    (i : Fin n) (b : R) (hb : p ^ cost (t+t) i i ∣ b) :
    Matrix.single i i b - Matrix.single (jump t i) (jump t i) b ∈
      bracketSpan (matrixBracket R n) (weightSL p n t) := by
  obtain ⟨a,rfl⟩ := hb
  have hi := jump_ne t hs i
  refine Submodule.subset_span ⟨_,weight_single p t i _ hi 1,
    _,weight_single p t _ i hi.symm a,?_⟩
  rw [mul_one,bracket_diag,jump_split t i i,pow_add,mul_assoc]

theorem weight_diag_bracket (p : R) (t : ℕ) (hn : 3 ≤ n)
    (hs : 0 < t%n) (cop : Nat.Coprime t n)
    (i : Fin n) (b : R) (hb : p ^ cost (t+t) i i ∣ b) :
    Matrix.single i i b - Matrix.single (⟨0,by omega⟩ : Fin n) ⟨0,by omega⟩ b ∈
      bracketSpan (matrixBracket R n) (weightSL p n t) := by
  let f : ℕ → Fin n := fun a => ⟨(a*t)%n,Nat.mod_lt _ (by omega)⟩
  let o : Fin n := ⟨0,by omega⟩
  have step (a : ℕ) : f (a+1) = jump t (f a) := by
    apply Fin.ext
    change ((a+1)*t)%n = (t+(a*t)%n)%n
    rw [add_mul,one_mul,add_comm (a*t),Nat.add_mod_mod]
  let S := bracketSpan (matrixBracket R n) (weightSL p n t)
  have all (a : ℕ) : Matrix.single (f a) (f a) b - Matrix.single o o b ∈ S := by
    induction a with
    | zero =>
      have e : f 0 = o := by apply Fin.ext; simp [f,o]
      rw [e,sub_self]
      exact S.zero_mem
    | succ a ih =>
      have e := weight_edge_bracket p t hs (f a) b (by rw [cost_diag (t+t) (f a) i]; exact hb)
      rw [step]
      have he := S.sub_mem ih e
      convert he using 1
      abel
  obtain ⟨a,ha⟩ := multiples_cover t cop i
  have he := all a
  rw [show f a = i from Fin.ext ha] at he
  exact he

theorem weightSL_double (p : R) (t : ℕ) (hn : 3 ≤ n)
    (hs : 0 < t%n) (cop : Nat.Coprime t n) :
    bracketSpan (matrixBracket R n) (weightSL p n t) = weightSL p n (t+t) := by
  apply le_antisymm (upper_bracket p n t)
  intro A hA
  apply trace_decompose _ A hA.1 ⟨0,by omega⟩
  · intro i j hij
    obtain ⟨a,ha⟩ := hA.2 i j
    rw [ha]
    exact weight_off_bracket p t hn hs i j hij a
  · exact fun i => weight_diag_bracket p t hn hs cop i _ (hA.2 i i)

end Q473Plus.Exact.Words
