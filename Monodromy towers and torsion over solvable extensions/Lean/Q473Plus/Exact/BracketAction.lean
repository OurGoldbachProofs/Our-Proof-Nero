import Q473Plus.Exact.FormalInverse
namespace Q473Plus.Exact
open Module
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

noncomputable def bracketAction (K : Type) [Field K] [Algebra K A] (x : A) :
    Module.End K (A × K) where
  toFun v := (x*v.1-v.1*x+v.2 • x,0)
  map_add' := by
    intro u v
    simp only [Prod.fst_add,Prod.snd_add,mul_add,add_mul,add_smul,Prod.mk_add_mk,add_zero]
    congr 1
    abel
  map_smul' := by
    intro c v
    simp only [Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,mul_smul_comm,smul_add,
      smul_sub,smul_eq_mul,RingHom.id_apply,Prod.smul_mk,smul_zero,mul_smul,mul_zero]

theorem bracket_neg (x : A) : bracketAction K (-x) = -bracketAction K x := by
  apply LinearMap.ext
  intro v
  change (-x*v.1-v.1*(-x)+v.2 • (-x), (0 : K)) = (-(x*v.1-v.1*x+v.2 • x), -0)
  simp only [neg_mul,mul_neg,smul_neg,neg_zero]
  congr 1
  abel

theorem bracket_words (v : List A) (x : A) :
    ((v.map (bracketAction K)).prod (x,0)) =
      (v.foldr (fun a b => a*b-b*a) x,0) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,ih,List.foldr_cons]
    simp [bracketAction]

theorem bracket_last (l : List A) (x : A) :
    (((l ++ [x]).map (bracketAction K)).prod ((0 : A),1)) =
      (l.foldr (fun a b => a*b-b*a) x,0) := by
  rw [List.map_append,List.prod_append,mul_apply_eq_comp]
  have eq : (([x].map (bracketAction K)).prod ((0 : A),1)) = (x,0) := by
    simp [bracketAction]
  rw [eq,bracket_words]
end Q473Plus.Exact
