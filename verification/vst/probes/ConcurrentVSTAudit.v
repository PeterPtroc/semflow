(* Optional probe using the installed VST 2.15 logical interfaces. The
   whole-program machine is probed separately because it is not installed. *)
From VST.concurrency Require Import conclib lock_specs.
From VST.atomics Require Import verif_lock.
From VST.veric Require Import SequentialClight2.
From SemFlow Require Import BufferLock.

Check lock_impl.
Check acquire_spec.
Check release_spec_simple.
Check spawn_spec.
Check atomic_impl.
Check SequentialClight2.juicy_dry_ext_spec.
Print Assumptions body_acquire.
Print Assumptions body_release.
Print Assumptions BufferLock.begin_get_resources_use_verified_buffer.
