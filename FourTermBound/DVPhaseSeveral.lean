module

public import FourTermBound.DVPhaseOne
public import FourTermBound.DVPivotSystem

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Phase
variable {n k m d q : ℕ} {J : Box} {V : Progressions J.n} {b c L r : ℝ}
  {f : Pt J.n → ℝ} {a : Vec J.n} {i : Fin J.n}

variable {g : Fin m → Pt J.n → ℝ} (P : ∀ j, Parts J L (g j))

def commonQ := ∏ j, (P j).q

lemma common_pos : 0 < commonQ P := prod_pos (fun j _ => (P j).pos)

lemma common_le : (commonQ P:ℝ) ≤ exp (m*L) := by
  rw [commonQ,Nat.cast_prod]
  have hh := prod_le_prod₀ (s:=univ) (fun j _ => Nat.cast_nonneg (α:=ℝ) (P j).q)
    (fun j _ => (P j).cost)
  simpa only [prod_const,card_univ,Fintype.card_fin,exp_nat_mul] using hh

lemma divisor (j : Fin m) : (P j).q ∣ commonQ P :=
  dvd_prod_of_mem (fun t => (P t).q) (mem_univ j)

def terms : Pt J.n →+ Pt m where
  toFun x j := ((commonQ P / (P j).q:ℕ):ℤ) * (P j).num x
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

lemma terms_at (x : Pt J.n) (j : Fin m) :
    DQ.frac (commonQ P) (terms P x) j = ((P j).num x:ℝ)/(P j).q := by
  have he : ((commonQ P / (P j).q:ℕ):ℝ) * (P j).q = commonQ P := by
    exact_mod_cast Nat.div_mul_cancel (divisor P j)
  have hp : (0:ℝ) < commonQ P := by exact_mod_cast common_pos P
  have hj : (0:ℝ) < (P j).q := by exact_mod_cast (P j).pos
  simp only [DQ.frac,terms,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_mul,Int.cast_natCast]
  rw [div_eq_div_iff hp.ne' hj.ne']
  linarith only [congrArg (fun z => ((P j).num x:ℝ)*z) he]

def constant (g : Fin m → Pt J.n → ℝ) : Vec m := fun j => g j 0

def error (x : Pt J.n) : Vec m := fun j => (P j).e x

def smooth (x : Pt J.n) : Vec m := constant g + error P x

def rational (x : Pt J.n) : Vec m := DQ.frac (commonQ P) (terms P x)

lemma decomposition (x : Pt J.n) (j : Fin m) :
    g j x = smooth P x j + rational P x j := by
  rw [rational,terms_at]
  exact (P j).spec x

lemma error_le {x : Pt J.n} (hx : x ∈ J.sites) :
    Bounded (error P x) (J.n*exp (2*L)) :=
  fun j => (P j).bound _ hx

lemma respects (G : Pt n →+ Pt m) {x y : Pt n} (h : Smoothing.Matches q x y) :
    Smoothing.Matches q (G x) (G y) := by
  choose u hu using h
  have he : x-y = (q:ℤ) • u := by
    funext i
    simpa only [Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id] using hu i
  have hm := congrArg G he
  rw [map_sub,map_zsmul] at hm
  intro i
  exact ⟨G u i,by simpa only [Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id] using congrFun hm i⟩

end Phase
end FourTerm
