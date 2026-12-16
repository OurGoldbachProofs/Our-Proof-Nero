import Q473Plus.Exact.RealizationDepth

namespace Q473Plus.Exact.Words

variable {n : ℕ}

def cost (t : ℕ) (i j : Fin n) := entryDepth (t/n) n (t%n) i.val j.val

theorem cost_le (t : ℕ) (i j : Fin n) (b : ℕ) :
    cost t i j ≤ b ↔ t + i.val ≤ b*n + j.val := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [cost,entry_min i.isLt j.isLt (Nat.mod_lt t hn).le,mul_comm (t/n),Nat.div_add_mod]

theorem cost_add (t u : ℕ) (i k j : Fin n) :
    cost (t+u) i j ≤ cost t i k + cost u k j := by
  have h := (cost_le t i k _).mp le_rfl
  have h' := (cost_le u k j _).mp le_rfl
  rw [cost_le,add_mul]
  omega

def jump (t : ℕ) (i : Fin n) : Fin n :=
  ⟨(t+i.val)%n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem jump_eq (t : ℕ) (i : Fin n) :
    cost t i (jump t i)*n + (jump t i).val = t+i.val := by
  have h := Nat.div_add_mod (t+i.val) n
  rw [mul_comm n] at h
  have le := (cost_le t i (jump t i) ((t+i.val)/n)).mpr h.ge
  have hm := Nat.mul_le_mul_right n le
  have hl := (cost_le t i (jump t i) _).mp le_rfl
  change (t+i.val)/n*n + (jump t i).val = t+i.val at h
  omega

theorem jump_ne (t : ℕ) (hs : 0 < t % n) (i : Fin n) : i ≠ jump t i := by
  intro he
  have h := jump_eq t i
  rw [← he] at h
  have hd : n ∣ t := ⟨cost t i i,by rw [mul_comm]; omega⟩
  exact hs.ne' (Nat.mod_eq_zero_of_dvd hd)

theorem jump_split (t : ℕ) (i j : Fin n) :
    cost (t+t) i j = cost t i (jump t i) + cost t (jump t i) j := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h := jump_eq t i
  have h' := (cost_le (t+t) i j _).mp le_rfl
  have h0 : i.val < n := i.isLt
  have h1 : j.val < n := j.isLt
  have h2 : (jump t i).val < n := (jump t i).isLt
  have le : cost t i (jump t i) ≤ cost (t+t) i j := by
    by_contra! bad
    have mul := Nat.mul_le_mul_right n (show cost (t+t) i j + 1 ≤ cost t i (jump t i) by omega)
    rw [add_mul,one_mul] at mul
    omega
  have diff : cost t (jump t i) j ≤ cost (t+t) i j - cost t i (jump t i) := by
    rw [cost_le,Nat.sub_mul]
    have := Nat.mul_le_mul_right n le
    omega
  exact le_antisymm (cost_add t t i _ j) (by omega)

theorem multiples_cover (t : ℕ) (cop : Nat.Coprime t n) (i : Fin n) :
    ∃ k : ℕ, (k*t)%n = i.val := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let f : Fin n → Fin n := fun a => ⟨(a.val*t)%n,Nat.mod_lt _ hn⟩
  have le (a b : Fin n) (eq : f a = f b) : a.val ≤ b.val := by
    by_contra! h
    have e : (a.val*t)%n = (b.val*t)%n := congrArg Fin.val eq
    have hd : n ∣ (a.val-b.val)*t := by
      rw [Nat.sub_mul]
      have ha := Nat.div_add_mod (a.val*t) n
      have hb := Nat.div_add_mod (b.val*t) n
      refine ⟨(a.val*t)/n-(b.val*t)/n,?_⟩
      rw [Nat.mul_sub]
      omega
    have hh := cop.symm.dvd_of_dvd_mul_right hd
    have := Nat.le_of_dvd (show 0 < a.val-b.val by omega) hh
    omega
  have inj : Function.Injective f := fun a b h => Fin.ext (le_antisymm (le a b h) (le b a h.symm))
  obtain ⟨k,hk⟩ := (Finite.injective_iff_surjective.mp inj) i
  exact ⟨k.val,congrArg Fin.val hk⟩

end Q473Plus.Exact.Words
