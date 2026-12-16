import Q473Plus.Exact.RealizationStandard

namespace Q473Plus.Exact.Words

variable {p n : ℕ} [Fact p.Prime]

def generatorImage (t : ℕ) (first last middle : Fin n)
    (v : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) : Prop :=
  ∃ A B C E : Matrix (Fin n) (Fin n) ℤ_[p],
    (weighted (p : ℤ_[p]) (t/n) (t%n) A).trace = 0 ∧
    (weighted (p : ℤ_[p]) (t/n) (t%n) B).trace = 0 ∧
    (weighted (p : ℤ_[p]) (t/n) (t%n) C).trace = 0 ∧
    (weighted (p : ℤ_[p]) (t/n) (t%n) E).trace = 0 ∧
    v = (fun i => weighted (p : ℤ_[p]) (t/n) (t%n) A i last +
      weighted (p : ℤ_[p]) (t/n) (t%n) B i middle,
      fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) A first j) +
      p • (fun i => weighted (p : ℤ_[p]) (t/n) (t%n) C i last,
        fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) E first j)

theorem generator_iff (t : ℕ) (hs : 0 < t % n)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle ≠ first) (hm' : middle ≠ last)
    (J : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (hJ : J ≤ (coordinateScale p n t).range)
    (readJ : ∀ x : (coordinateScale p n t).range, x.val ∈ J ↔
      integralImage PadicInt.toZMod (p : ℤ_[p]) (t/n) (t%n) first last middle
        (normalizedReduction p n t x))
    (v : (Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) :
    v ∈ J ↔ generatorImage t first last middle v := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) first.isLt
  have std := standard_action (p := p) t hs first last middle hf hl hm hm'
  constructor
  · intro hv
    obtain ⟨A,B,e,hA,hB,he,eq⟩ := (integral_action t hn first last middle hf hl
      ⟨v,hJ hv⟩).mp ((readJ _).mp hv)
    obtain ⟨u,rfl⟩ := (normalized_kernel t e).mp he
    obtain ⟨C,E,hC,hE,hu⟩ := (std u.val).mp u.property
    refine ⟨A,B,C,E,hA,hB,hC,hE,?_⟩
    rw [← hu]
    exact eq
  · rintro ⟨A,B,C,E,hA,hB,hC,hE,rfl⟩
    let u : (coordinateScale p n t).range :=
      ⟨(fun i => weighted (p : ℤ_[p]) (t/n) (t%n) C i last,
        fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) E first j),
        (std _).mpr ⟨C,E,hC,hE,rfl⟩⟩
    obtain ⟨x,y,hx,hy,_⟩ := weighted_readout PadicInt.toZMod (p : ℤ_[p])
      (by simp) (t/n) (t%n) (Nat.mod_lt t hn).le first last middle hf hl A B
    let z : (coordinateScale p n t).range :=
      ⟨(fun i => weighted (p : ℤ_[p]) (t/n) (t%n) A i last +
        weighted (p : ℤ_[p]) (t/n) (t%n) B i middle,
        fun j => -weighted (p : ℤ_[p]) (t/n) (t%n) A first j),
        ⟨(x,y),Prod.ext (funext fun i => (hx i).symm) (funext fun j => (hy j).symm)⟩⟩
    apply (readJ (z + p • u)).mpr
    exact (integral_action t hn first last middle hf hl _).mpr
      ⟨A,B,p • u,hA,hB,(normalized_kernel t _).mpr ⟨u,rfl⟩,rfl⟩

theorem generator_word_index (p : ℕ) [Fact p.Prime] {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (h : ℕ) (ht : n ≤ r * 2 ^ h) :
    ∃ (first last middle : Fin n) (J : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))),
      first.val = 0 ∧ last.val = n - 1 ∧ middle.val = (n + 1) / 2 - 1 ∧
      (∀ v, v ∈ J ↔ generatorImage (r * 2 ^ h) first last middle v) ∧
      J.relIndex ((planeMap first last middle).range.comap (residueReduction p n)) =
        p ^ (2*(r*2^h) - (2*n-2) + w h) := by
  obtain ⟨first,last,middle,J,hf,hl,hm,hJ,readJ,idx⟩ :=
    local_word_index p n bits period hq cop hu hun hr frac h ht
  obtain ⟨odd,hn⟩ := denominator hq hu hun cop frac
  have hs := (orbit bits period hq odd hu hun hr frac h).1
  have h1 : middle ≠ first := by intro e; rw [e] at hm; omega
  have h2 : middle ≠ last := by intro e; rw [e] at hm; omega
  exact ⟨first,last,middle,J,hf,hl,hm,
    generator_iff _ hs first last middle hf hl h1 h2 J hJ readJ,idx⟩

end Q473Plus.Exact.Words
