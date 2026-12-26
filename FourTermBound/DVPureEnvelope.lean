module

public import FourTermBound.DVActualBumps
public import FourTermBound.DVFreeRedraw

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

open CoeffRow
attribute [local irreducible] thresholdLarge wideCase

lemma rename_mon (e : Fin l → Fin n) (s t : Var l) :
    renamed e (mon s t) = mon (s.map e) (t.map e) := by
  rw [renamed]
  rcases mon_cases s t with h|h
  · rw [h]
  rw [h]
  exact mon_sym _ _

variable (D) (i) (m : Mono A.longs)

lemma rename_pair (s : Fin (realPairs p)) :
    renamed (keepLong A) (mon (some ((pureRow (A:=A) D i).pair s false))
       (some ((pureRow (A:=A) D i).pair s true))) =
    mon (some ((allRow (A:=A) D i).pair s false)) (some ((allRow (A:=A) D i).pair s true)) := by
  rw [rename_mon]
  rfl

lemma rename_root :
    renamed (keepLong A) (mon none none) = mon none none := by rw [rename_mon];rfl

lemma design_iff : (allRow (A:=A) D i).designated (renamed (keepLong A) m) ↔
    (pureRow (A:=A) D i).designated m := by
  unfold designated
  exact exists_congr fun s => by
    rw [← rename_pair,(renamed_inj (keep_inj A)).eq_iff]

lemma root_iff : renamed (keepLong A) m = mon none none ↔ m = mon none none := by
  rw [← rename_root (A:=A),(renamed_inj (keep_inj A)).eq_iff]

lemma prom_iff : (allRow (A:=A) D i).prominent (renamed (keepLong A) m) ↔
    (pureRow (A:=A) D i).prominent m := by
  simp only [prominent,root_iff,design_iff]

lemma extent_kept (s : Var A.longs) :
    (allRow (A:=A) D i).extent (s.map (keepLong A)) = (pureRow (A:=A) D i).extent s := by
  cases s with
  | none => rfl
  | some j => exact congrArg Nat.cast (A.sides_long j)

lemma length_kept :
    (allRow (A:=A) D i).length (renamed (keepLong A) m) = (pureRow (A:=A) D i).length m := by
  rw [renamed,length_mon,extent_kept,extent_kept]
  rfl

lemma all_envelope {Y : ℝ} (hy : 0 < Y) {z : Word A.total}
    (hp : z ∈ bigPool (A:=A) D i Y) (hw : bigWeight (A:=A) D i Y z ≠ 0) :
    (allRow (A:=A) D i).Envelope (fun m => (z m:ℝ)/Y) := by
  rw [bigPool] at hp
  rw [bigWeight] at hw
  split at hp
  next h =>
    rw [ite_eq_left h] at hw
    exact (allRow (A:=A) D i).int_envelope A.big hy hw
  next h =>
    rw [ite_eq_right h] at hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    rw [show extendWord (keepLong A) v ∘ renamed (keepLong A) = v from
      funext (extend_read (keep_inj A) v)] at hw
    intro j
    by_cases hj : ∃ m, renamed (keepLong A) m = j
    · obtain ⟨s,rfl⟩ := hj
      have he := (pureRow (A:=A) D i).int_envelope A.big hy hw s
      simp only [extend_read (keep_inj A),CoeffRow.unit,amount,prom_iff,half,CoeffRow.center,design_iff,
        length_kept,root_iff] at he ⊢
      exact he
    have hd : ¬ (allRow (A:=A) D i).designated j := by
      rintro ⟨s,rfl⟩
      exact hj ⟨_,rename_pair D i s⟩
    have he : extendWord (keepLong A) v j = 0 := by
      simp only [extendWord,Finset.sum_apply,Pi.smul_apply]
      exact sum_eq_zero fun m _ => by
        simp [DM.unitAt,show j ≠ renamed (keepLong A) m from fun h' => hj ⟨m,h'.symm⟩]
    simp only [he,Int.cast_zero,zero_div,CoeffRow.center,ite_eq_right hd,sub_zero,abs_zero]
    exact ((allRow (A:=A) D i).profile A.big le_rfl j).pos.le

end LiftLaw
end DN
end FourTerm
