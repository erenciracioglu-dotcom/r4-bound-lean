module

public import FourTermBound.DVKeepProducts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]


open CoeffRow
variable (D : Products p A.a (DS.rest p A.a))


lemma paired_inj (A : Chart p w U) : Function.Injective A.paired := by
  intro s t h
  have he := congrArg Fin.val h
  rw [A.paired_idx,A.paired_idx] at he
  exact Fin.ext (Nat.add_left_cancel he)

lemma pair_inj (i : Fin A.a) : Function.Injective (pairMono (A:=A) D i) := by
  intro s t h
  rcases mon_eq h with ⟨h₁,_⟩|⟨h₁,_⟩
  · exact (D.rows i s i t (paired_inj A (Option.some.inj h₁))).2
  exact False.elim (D.disjoint i s i t (paired_inj A (Option.some.inj h₁)))

def marked (i : Fin A.a) : Finset (Mono A.total) :=
  insert (mon none none) (univ.image (pairMono (A:=A) D i))

lemma marked_root (i : Fin A.a) :
    mon none none ∉ univ.image (pairMono (A:=A) D i) := by
  intro he
  obtain ⟨s,_,hs⟩ := mem_image.mp he
  exact (allRow (A:=A) D i).at_root ⟨s,hs.symm⟩

lemma mem_marked (i : Fin A.a) (m : Mono A.total) :
    m ∈ marked (A:=A) D i ↔ (allRow (A:=A) D i).prominent m := by
  simp only [marked,mem_insert,mem_image,mem_univ,true_and,prominent,designated]
  exact or_congr Iff.rfl (exists_congr fun _ => eq_comm)

def theta (A : Chart p w U) (z : Pt A.total) (i : Fin (DS.rest p A.a)) :=
  (z (A.paired i):ℝ)/(T p:ℝ)

def rowTerm (A : Chart p w U) (L : A.Coeff) (z : Pt A.total) (i : Fin A.a)
    (m : Mono A.total) :=
  (atMono (A.homogeneous z) m:ℝ) * realized A L i m

lemma retained_sum (ht : Tracks A D L) (z : Pt A.total) (i : Fin A.a) :
    ∑ m ∈ marked (A:=A) D i, rowTerm A L z i m = D.out (theta A z) i := by
  rw [marked,sum_insert (marked_root D i),sum_image (pair_inj D i).injOn,Products.out]
  congr 1
  · rw [ht.1,rowTerm,at_mon]
    simp [Chart.homogeneous]
  refine sum_congr rfl fun k _ => ?_
  rw [ht.2,rowTerm,pairMono,at_mon,Chart.homogeneous,Chart.homogeneous,
    Int.cast_mul,theta,theta]
  have hp := time_pos p
  field_simp

lemma discarded (hf : FitsProducts A D L) (z : Pt A.total) (hz : z ∈ A.box.sites) (i : Fin A.a)
    (m : Mono A.total) (hm : m ∉ marked (A:=A) D i) :
    |rowTerm A L z i m| ≤ sigma p := by
  rw [rowTerm,abs_mul,mul_comm]
  apply (mul_le_mul_of_nonneg_left (all_allowed (site_allowed hz) D i m) (abs_nonneg _)).trans
  exact (hf i).rest ((mem_marked D i m).not.mp hm)

lemma mon_bound (A : Chart p w U) (call : Call p C δ w t I f U) :
    (Fintype.card (Mono A.total):ℝ) ≤ 4*B p^2 := by
  apply (Nat.cast_le (α:=ℝ) |>.mpr mon_count).trans
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have hc : (A.total:ℝ)+1 ≤ 2*B p := by linarith only [show (A.total:ℝ) ≤ B p from A.parameters.dim call,A.big]
  exact (pow_le_pow_left₀ (by positivity) hc 2).trans_eq (by ring)

include call in
theorem retained_error (hf : FitsProducts A D L) (ht : Tracks A D L) {z : Pt A.total}
    (hz : z ∈ A.box.sites) (i : Fin A.a) :
    |(∑ m, rowTerm A L z i m) - D.out (theta A z) i| ≤ 4*B p^2*sigma p := by
  rw [← retained_sum D ht,← sum_sdiff (subset_univ (marked (A:=A) D i)),add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun m hm => discarded D hf z hz i m (mem_sdiff.mp hm).2).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_univ _)).trans (mon_bound A call)) (exp_pos _).le

end LiftLaw
end DN
end FourTerm
