import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/- Last marked valuations. States at time t are before letter t. -/
namespace LastMark
open Classical
noncomputable section
variable {A Q : Type}

abbrev Word (A : Type) := ℕ → Bool × A

def Occ (w : Word A) (t : ℕ) (x : A) : Prop :=
  (w t).1 = true ∧ (w t).2 = x

def Seen (w : Word A) (n : ℕ) : Set A :=
  {x | ∃ i < n, Occ w i x}

def Often (w : Word A) : Prop := ∀ n, ∃ t ≥ n, (w t).1 = true

def Last (w : Word A) (t : ℕ) : Prop :=
  (w t).1 = true ∧ ∀ j > t, (w j).1 ≠ true

def Lang (w : Word A) : Prop :=
  Often w ∨ ∃ t, Last w t ∧ (w t).2 ∈ Seen w t

structure Machine (A Q : Type) where
  start : Q → Prop
  step : Q → Bool × A → Q → Prop
  good : Q → Prop

variable (M : Machine A Q)
def Accept (w : Word A) : Prop :=
  ∃ r : ℕ → Q, M.start (r 0) ∧ (∀ i, M.step (r i) (w i) (r (i+1))) ∧
    ∃ n, ∀ i ≥ n, M.good (r i)

def Prefix (w : Word A) (r : ℕ → Q) (n : ℕ) : Prop :=
  M.start (r 0) ∧ ∀ i < n, M.step (r i) (w i) (r (i+1))

def Need (q : Q) : Set A :=
  {x | ∀ (w : Word A) (r : ℕ → Q) (n : ℕ), Prefix M w r n → r n = q → x ∈ Seen w n}

theorem back {p q : Q} {a : Bool × A} {x : A}
    (h : M.step p a q) (ha : ¬ (a.1 = true ∧ a.2 = x)) (hx : x ∈ Need M q) :
    x ∈ Need M p := by
  intro w r n hp he
  let v := fun i => if i = n then a else w i
  let s := fun i => if i = n+1 then q else r i
  have hs : Prefix M v s (n+1) := by
    refine ⟨by simpa [s] using hp.1, ?_⟩
    intro i hi
    by_cases e : i = n
    · subst i; simpa [v,s,he] using h
    · simpa [s,v,e,show i ≠ n+1 by omega] using hp.2 i (by omega)
  obtain ⟨i,hi,ho⟩ := hx v s (n+1) hs (by simp [s])
  by_cases e : i = n
  · exact False.elim (ha (by simpa [Occ,v,e] using ho))
  exact ⟨i,by omega,by simpa [Occ,v,e] using ho⟩

theorem before_mark (correct : ∀ w, Accept M w ↔ Lang w)
    {p : Q} {x : A} (s : ℕ → Q) (v : Word A)
    (first : M.step p (true,x) (s 0)) (blank : ∀ k, (v k).1 ≠ true)
    (path : ∀ k, M.step (s k) (v k) (s (k+1))) (safe : ∀ k, M.good (s k)) :
    x ∈ Need M p := by
  intro w r n h he
  let u : Word A := fun i => if i < n then w i else
    if i = n then (true,x) else v (i-(n+1))
  let f := fun i => if i ≤ n then r i else s (i-(n+1))
  have hu : Accept M u := by
    refine ⟨f, by simpa [f] using h.1, ?_, n+1, ?_⟩
    · intro i
      rcases lt_trichotomy i n with l|e|g
      · simpa [f,u,l,l.le,show i+1 ≤ n by omega] using h.2 i l
      · subst i; simpa [u,f,he,show ¬ n+1 ≤ n by omega] using first
      · simpa [u,f,g.not_ge,Ne.symm g.ne,
          show ¬ i < n by omega,show ¬ i+1 ≤ n by omega,
          show i+1-(n+1) = i-(n+1)+1 by omega] using path (i-(n+1))
    · intro i hi; simpa [f,show ¬ i ≤ n by omega] using safe (i-(n+1))
  have last : Last u n := by
    refine ⟨by simp [u], fun j hj => ?_⟩
    simpa [u,show ¬ j < n by omega,hj.ne'] using blank (j-(n+1))
  rcases (correct u).mp hu with hinf | ⟨j,hj,hseen⟩
  · obtain ⟨k,hk,hk'⟩ := hinf (n+1)
    exact False.elim (last.2 k hk hk')
  have ej : j = n := by
    rcases lt_trichotomy j n with l|e|g
    · exact False.elim (hj.2 n l last.1)
    · exact e
    · exact False.elim (last.2 j g hj.1)
  subst j
  obtain ⟨i,hi,ho⟩ := hseen
  exact ⟨i,hi,by simpa [Occ,u,hi] using ho⟩

variable [Fintype Q]

theorem pump (w : Word A) (r : ℕ → Q) (t : ℕ)
    (correct : ∀ v, Accept M v ↔ Lang v)
    (path : ∀ k, M.step (r k) (w k) (r (k+1)))
    (safe : ∀ k ≥ t, M.good (r k))
    (mark : (w t).1 = true)
    (gap : ∀ k < Fintype.card Q, (w (t+1+k)).1 ≠ true) :
    (w t).2 ∈ Need M (r t) := by
  let d := Fintype.card Q
  let a := fun i : Fin (d+1) => r (t+1+i.val)
  have hn : ¬ Function.Injective a := by
    intro hi
    have h := Fintype.card_le_of_injective a hi
    rw [Fintype.card_fin] at h
    exact Nat.not_succ_le_self d h
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,e,ne⟩ := hn
  have pair : ∃ b c : ℕ, b < c ∧ c ≤ d ∧ r (t+1+b) = r (t+1+c) := by
    rcases lt_or_gt_of_ne ne with l|g
    · exact ⟨i,j,l,Nat.le_of_lt_succ j.isLt,e⟩
    · exact ⟨j,i,g,Nat.le_of_lt_succ i.isLt,e.symm⟩
  obtain ⟨b,c,bc,cd,eq⟩ := pair
  let next := fun k : ℕ => if k+1 = c then b else k+1
  let idx := fun k : ℕ => next^[k] 0
  have recu (k : ℕ) : idx (k+1) = next (idx k) := Function.iterate_succ_apply' next k 0
  have bound (k : ℕ) : idx k < c := by
    induction k with
    | zero => change 0 < c; omega
    | succ k ih => rw [recu]; unfold next; split <;> omega
  apply before_mark M correct (fun k => r (t+1+idx k)) (fun k => w (t+1+idx k))
  · have h := path t
    rwa [show (true,(w t).2) = w t by rw [← mark]]
  · exact fun k => gap _ (lt_of_lt_of_le (bound k) cd)
  · intro k
    have h := path (t+1+idx k)
    rw [Nat.add_assoc (t+1) (idx k) 1] at h
    rw [recu]
    unfold next
    split
    · rename_i h'
      rw [h',← eq] at h
      exact h
    · exact h
  · exact fun k => safe _ (by omega)

variable [Fintype A] [Nonempty A]

theorem schedule (S : Set A) (d : ℕ) :
    ∃ w : Word A, (∀ t, (w t).1 = true → (w t).2 ∈ S) ∧
      (∀ x ∈ S, ∀ n, ∃ t ≥ n, Occ w t x) ∧
      ∀ t, (w t).1 = true → ∀ k < d, (w (t+1+k)).1 ≠ true := by
  let m := Fintype.card A
  have pm : 0 < m := Fintype.card_pos
  let e := Fintype.equivFin A
  let D := d+1
  have pd : 0 < D := Nat.succ_pos _
  let addr := fun i : ℕ => e.symm ⟨(i / D) % m, Nat.mod_lt _ pm⟩
  let w : Word A := fun i => (decide (i % D = 0 ∧ addr i ∈ S), addr i)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro t h; exact (of_decide_eq_true h).2
  · intro x hx n
    let a := (e x).val
    have ha : a < m := (e x).isLt
    let b := a + m * n
    have nb : n ≤ b := by
      have := Nat.mul_le_mul_right n pm
      simp only [Nat.one_mul] at this
      unfold b; omega
    have eq : addr (D*b) = x := by
      apply e.injective
      unfold addr
      rw [e.apply_symm_apply]
      apply Fin.ext
      change (D*b / D) % m = a
      rw [Nat.mul_div_cancel_left _ pd]
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt ha)
    refine ⟨D*b, le_trans nb ?_, ?_⟩
    · simpa using Nat.mul_le_mul_right b pd
    · simp [Occ,w,eq,hx]
  · intro t ht k hk
    have h0 : t % D = 0 := (of_decide_eq_true ht).1
    have h1 : 1+k < D := by unfold D; omega
    have hn : (t+1+k) % D ≠ 0 := by
      rw [Nat.add_assoc, Nat.add_mod, h0, Nat.zero_add, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h1]
      omega
    simp [w,hn]

theorem supports (correct : ∀ w, Accept M w ↔ Lang w) :
    Function.Surjective (Need M) := by
  intro S
  by_cases hS : S.Nonempty
  · obtain ⟨w,inside,freq,gap⟩ := schedule S (Fintype.card Q)
    obtain ⟨x,hx⟩ := hS
    have inf : Often w := by
      intro n
      obtain ⟨t,ht,ho⟩ := freq x hx n
      exact ⟨t,ht,ho.1⟩
    obtain ⟨r,init,path,n,safe⟩ := (correct w).mpr (Or.inl inf)
    refine ⟨r n, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨i,_,h1,h2⟩ := hy w r n ⟨init,fun i _ => path i⟩ rfl
      exact h2 ▸ inside i h1
    · intro y hy
      obtain ⟨t,nt,ot⟩ := freq y hy n
      suffices ∀ i, n ≤ i → i ≤ t → y ∈ Need M (r i) from this n le_rfl nt
      intro i hi hit
      induction hit using Nat.decreasingInduction with
      | self =>
        rw [← ot.2]
        exact pump M w r t correct path (fun k hk => safe k (le_trans nt hk))
          ot.1 (gap t ot.1)
      | of_succ i lt ih =>
        by_cases h : Occ w i y
        · rw [← h.2]
          exact pump M w r i correct path (fun k hk => safe k (le_trans hi hk))
            h.1 (gap i h.1)
        · exact back M (path i) h (ih (by omega))
  · let w : Word A := fun _ => (true, Classical.arbitrary A)
    obtain ⟨r,h,_⟩ := (correct w).mpr (Or.inl (fun n => ⟨n,le_rfl,rfl⟩))
    refine ⟨r 0,Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨i,hi,_⟩ := hx w r 0 ⟨h,by intro i hi; omega⟩ rfl
      omega
    · exact fun x hx => False.elim (hS ⟨x,hx⟩)

theorem lower (correct : ∀ w, Accept M w ↔ Lang w) :
    2 ^ Fintype.card A ≤ Fintype.card Q := by
  classical
  rw [← Fintype.card_set]
  exact Fintype.card_le_of_surjective _ (supports M correct)

section Monitor
omit [Fintype A] [Nonempty A]
def update (q : Set A × Bool) (a : Bool × A) : Set A × Bool :=
  if a.1 then (insert a.2 q.1, decide (a.2 ∈ q.1)) else q

def monitor (A : Type) : Machine A (Set A × Bool) where
  start q := q = (∅,false)
  step p a q := q = update p a
  good q := q.2 = true

def trace (w : Word A) : ℕ → Set A × Bool
  | 0 => (∅,false)
  | n+1 => update (trace w n) (w n)

theorem history (w : Word A) (n : ℕ) : (trace w n).1 = Seen w n := by
  induction n with
  | zero => ext; simp [trace,Seen]
  | succ n ih =>
    ext x
    have splitSeen : x ∈ Seen w (n+1) ↔ Occ w n x ∨ x ∈ Seen w n := by
      constructor
      · rintro ⟨i,hi,ho⟩
        by_cases h : i = n
        · exact Or.inl (h ▸ ho)
        · exact Or.inr ⟨i,by omega,ho⟩
      · rintro (h|⟨i,hi,ho⟩)
        · exact ⟨n,by omega,h⟩
        · exact ⟨i,by omega,ho⟩
    rw [splitSeen,trace]
    by_cases h : (w n).1 = true <;> simp [update,h,ih,Occ,eq_comm]

theorem flag (w : Word A) (n : ℕ) (h : (w n).1 = true) :
    (trace w (n+1)).2 = true ↔ (w n).2 ∈ Seen w n := by
  simp [trace,update,h,history]

theorem witness (w : Word A) (n : ℕ) (h : (trace w n).2 = true) :
    ∃ i < n, (w i).1 = true ∧ (w i).2 ∈ Seen w i ∧
      ∀ j > i, j < n → (w j).1 ≠ true := by
  induction n with
  | zero => simp [trace] at h
  | succ n ih =>
    by_cases b : (w n).1 = true
    · exact ⟨n,by omega,b,(flag w n b).mp h,by intro j hj hk; omega⟩
    · obtain ⟨i,hi,m,s,f⟩ := ih (by simpa [trace,update,b] using h)
      refine ⟨i,by omega,m,s,?_⟩
      intro j hj hk
      by_cases e : j = n
      · rwa [e]
      exact f j hj (by omega)

theorem persist (w : Word A) (t : ℕ) (h : (trace w t).2 = true)
    (rep : ∀ i ≥ t, (w i).1 = true → (w i).2 ∈ Seen w i) :
    ∀ n ≥ t, (trace w n).2 = true := by
  intro n hn
  induction hn with
  | refl => exact h
  | step hi ih =>
    rename_i i
    by_cases b : (w i).1 = true
    · exact (flag w i b).mpr (rep i hi b)
    · simpa [trace,update,b] using ih
end Monitor

omit [Nonempty A] in
theorem monitor_correct (w : Word A) : Accept (monitor A) w ↔ Lang w := by
  constructor
  · rintro ⟨r,init,path,n,safe⟩
    have eq (i : ℕ) : r i = trace w i := by
      induction i with
      | zero => exact init
      | succ i ih =>
        have hh : r (i+1) = update (r i) (w i) := path i
        rw [hh,ih]; rfl
    by_cases inf : Often w
    · exact Or.inl inf
    unfold Often at inf
    push Not at inf
    obtain ⟨k,hk⟩ := inf
    have h : (trace w (n+k)).2 = true := by
      rw [← eq]; exact safe _ (by omega)
    obtain ⟨i,hi,m,s,f⟩ := witness w _ h
    refine Or.inr ⟨i,⟨m,?_⟩,s⟩
    intro j hj
    by_cases e : j < n+k
    · exact f j hj e
    · exact hk j (by omega)
  · intro hl
    refine ⟨trace w,rfl,fun _ => rfl,?_⟩
    rcases hl with inf | ⟨t,ht,hseen⟩
    · let first := fun x : A => if h : ∃ i, Occ w i x then Nat.find h else 0
      let k := Finset.univ.sup first + 1
      have rep : ∀ i ≥ k, (w i).1 = true → (w i).2 ∈ Seen w i := by
        intro i hi hm
        let x := (w i).2
        have he : ∃ j, Occ w j x := ⟨i,hm,rfl⟩
        have hlt : first x < i := lt_of_lt_of_le
          (Nat.lt_succ_of_le (Finset.le_sup (f := first) (Finset.mem_univ x))) hi
        exact ⟨first x,hlt,by simpa only [first,dite_eq_left he] using Nat.find_spec he⟩
      obtain ⟨t,ht,hm⟩ := inf k
      exact ⟨t+1,persist w _ ((flag w t hm).mpr (rep t ht hm))
        (fun i hi => rep i (by omega))⟩
    · exact ⟨t+1,persist w _ ((flag w t ht.1).mpr hseen)
        (fun i hi hm => False.elim (ht.2 i hi hm))⟩

abbrev Bits (n : ℕ) := Fin n → Bool

inductive Form (n : ℕ) where
  | top
  | mark
  | bit (i : Fin n)
  | neg (a : Form n)
  | both (a b : Form n)
  | either (a b : Form n)
  | X (a : Form n)
  | F (a : Form n)
  | G (a : Form n)

namespace Form
variable {n : ℕ}

def size : Form n → ℕ
  | top | mark | bit _ => 1
  | neg a | X a | F a | G a => a.size + 1
  | both a b | either a b => a.size + b.size + 1

def sat (w : Word (Bits n)) : Form n → ℕ → Prop
  | top, _ => True
  | mark, t => (w t).1 = true
  | bit i, t => (w t).2 i = true
  | neg a, t => ¬ sat w a t
  | both a b, t => sat w a t ∧ sat w b t
  | either a b, t => sat w a t ∨ sat w b t
  | X a, t => sat w a (t+1)
  | F a, t => ∃ j ≥ t, sat w a j
  | G a, t => ∀ j ≥ t, sat w a j

def lastM : Form n := both mark (X (G (neg mark)))

def matchBit (i : Fin n) : Form n :=
  either (both (bit i) (F (both lastM (bit i))))
    (both (neg (bit i)) (F (both lastM (neg (bit i)))))

def checks : List (Fin n) → Form n
  | [] => top
  | i :: l => both (matchBit i) (checks l)

def target (n : ℕ) : Form n :=
  either (G (F mark)) (F (both mark (both (X (F mark)) (checks (List.ofFn id)))))

theorem checks_size (l : List (Fin n)) : (checks l).size = 26 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [checks,size,ih,List.length_cons,show (matchBit i).size = 25 by rfl]
    omega

theorem size_target : (target n).size = 26*n + 12 := by
  simp only [target,size,checks_size,List.length_ofFn]
  omega

theorem match_iff (w : Word (Bits n)) (t j : ℕ) (h : Last w j) (lt : t < j) (i : Fin n) :
    sat w (matchBit i) t ↔ (w t).2 i = (w j).2 i := by
  have uniq (k : ℕ) (hk : Last w k) : k = j := by
    rcases lt_trichotomy k j with l|e|g
    · exact False.elim (hk.2 j l h.1)
    · exact e
    · exact False.elim (h.2 k g hk.1)
  change (((w t).2 i = true ∧ ∃ k ≥ t, Last w k ∧ (w k).2 i = true) ∨
      ((w t).2 i ≠ true ∧ ∃ k ≥ t, Last w k ∧ (w k).2 i ≠ true)) ↔ _
  constructor
  · rintro (⟨a,k,_,b,c⟩|⟨a,k,_,b,c⟩) <;> rw [uniq k b] at c <;> simp_all
  · intro e
    by_cases a : (w t).2 i = true
    · exact Or.inl ⟨a,j,lt.le,h,e ▸ a⟩
    · exact Or.inr ⟨a,j,lt.le,h,e ▸ a⟩

theorem all_bits (w : Word (Bits n)) (t j : ℕ) (h : Last w j) (lt : t < j)
    (l : List (Fin n)) : sat w (checks l) t ↔ ∀ i ∈ l, (w t).2 i = (w j).2 i := by
  induction l with
  | nil => simp [checks,sat]
  | cons i l ih =>
    rw [checks,sat,match_iff w t j h lt i,ih]
    simp

theorem exact_language (w : Word (Bits n)) : sat w (target n) 0 ↔ Lang w := by
  have bits (t j : ℕ) (h : Last w j) (lt : t < j) :
      sat w (checks (List.ofFn id)) t ↔ (w t).2 = (w j).2 := by
    rw [all_bits w t j h lt]
    simp [List.mem_ofFn,funext_iff]
  change ((∀ b ≥ 0, ∃ t ≥ b, (w t).1 = true) ∨ ∃ t ≥ 0, (w t).1 = true ∧ (∃ k ≥ t+1, (w k).1 = true) ∧
    sat w (checks (List.ofFn id)) t) ↔ _
  constructor
  · rintro (inf|⟨t,_,hm,⟨k,hk,mk⟩,hc⟩)
    · exact Or.inl (fun b => inf b (Nat.zero_le _))
    by_cases inf : Often w
    · exact Or.inl inf
    unfold Often at inf
    push Not at inf
    have ex : ∃ b, ∀ i ≥ b, (w i).1 ≠ true := inf
    let b := Nat.find ex
    have bound : ∀ i ≥ b, (w i).1 ≠ true := Nat.find_spec ex
    have kb : k < b := lt_of_not_ge (fun g => bound k g mk)
    have last : Last w (b-1) := by
      refine ⟨?_,fun i g => bound i (by omega)⟩
      by_contra hn
      have lb : b ≤ b-1 := by
        apply Nat.find_min' ex
        intro i hi
        by_cases e : i = b-1
        · rwa [e]
        · exact bound i (by omega)
      omega
    have lt : t < b-1 := by omega
    exact Or.inr ⟨_,last,t,lt,hm,(bits _ _ last lt).mp hc⟩
  · rintro (inf|⟨j,hj,t,lt,hm,eq⟩)
    · exact Or.inl (fun b _ => inf b)
    exact Or.inr ⟨t,Nat.zero_le _,hm,⟨j,lt,hj.1⟩,(bits _ _ hj lt).mpr eq⟩

end Form

theorem separation (n : ℕ) :
    ∃ φ : Form n, φ.size = 26*n + 12 ∧
      (∀ w, Accept (monitor (Bits n)) w ↔ Form.sat w φ 0) ∧
      ∀ (R : Type) [Fintype R] (B : Machine (Bits n) R),
        (∀ w, Accept B w ↔ Form.sat w φ 0) → 2 ^ (2 ^ n) ≤ Fintype.card R := by
  refine ⟨Form.target n,Form.size_target,
    fun w => (monitor_correct w).trans (Form.exact_language w).symm,?_⟩
  intro R inst B h
  have b := lower B (fun w => (h w).trans (Form.exact_language w))
  simpa [Bits,Fintype.card_fun] using b

/-- Universal runs must visit the complement of good infinitely often. -/
def Universal (B : Machine A Q) (w : Word A) : Prop :=
  ∀ r : ℕ → Q, B.start (r 0) → (∀ i, B.step (r i) (w i) (r (i+1))) →
    ∀ n, ∃ i ≥ n, ¬ B.good (r i)

omit [Fintype Q] [Fintype A] [Nonempty A] in
theorem dual (B : Machine A Q) (w : Word A) :
    Universal B w ↔ ¬ Accept B w := by
  unfold Accept Universal
  push Not
  rfl

theorem universal_separation (n : ℕ) :
    ∃ ψ : Form n, ψ.size = 26*n + 13 ∧
      (∀ w, Universal (monitor (Bits n)) w ↔ Form.sat w ψ 0) ∧
      ∀ (R : Type) [Fintype R] (B : Machine (Bits n) R),
        (∀ w, Universal B w ↔ Form.sat w ψ 0) → 2 ^ (2 ^ n) ≤ Fintype.card R := by
  obtain ⟨φ,len,ok,lb⟩ := separation n
  refine ⟨.neg φ, by rw [Form.size,len], ?_, ?_⟩
  · intro w; rw [dual,ok,Form.sat]
  · intro R inst B h
    apply lb R B
    intro w
    have e := h w
    rw [dual,Form.sat] at e
    exact not_iff_not.mp e

theorem monitor_size (n : ℕ) :
    Fintype.card (Set (Bits n) × Bool) = 2 * 2 ^ (2 ^ n) := by
  rw [Fintype.card_prod, Fintype.card_set]
  simp [Bits,Nat.mul_comm]

#print axioms monitor_size
#print axioms pump
#print axioms supports
#print axioms lower
#print axioms monitor_correct
#print axioms Form.size_target
#print axioms Form.exact_language
#print axioms separation
#print axioms dual
#print axioms universal_separation
end
end LastMark
