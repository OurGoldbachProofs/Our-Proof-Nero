import GapsBase
namespace Gaps.Density

theorem order231 {d : Fin 3 → ℕ} {π : Equiv.Perm (Fin 3)}
    (ord : HasOrder d π) (sep : Separated 2 d)
    (lo : π 2 < π 0) (hi : π 0 < π 1) :
    7 * d 2 < d 0 + d 1 + d 2 ∧ 4 * (d 0 + d 1 + d 2) < 7 * d 1 := by
  have a := (ord 2 0).mpr lo
  have b := (ord 0 1).mpr hi
  have c : d 2 * 2 < d 0 ∨ d 0 * 2 < d 2 := by
    exact_mod_cast sep 2 0 (by decide)
  have e : d 0 * 2 < d 1 ∨ d 1 * 2 < d 0 := by
    exact_mod_cast sep 0 1 (by decide)
  omega
#print axioms order231
end Gaps.Density
