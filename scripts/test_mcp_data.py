"""Run with the optional MCP dependencies and PYTHONPATH=scripts."""
import io
import json
import pathlib
import tempfile
import unittest
from unittest.mock import patch

try:
    from mcp.server import MCPServer
except ImportError:
    MCPServer = None


@unittest.skipIf(MCPServer is None, "requires the optional mcp>=2 dependency")
class DataSourceTests(unittest.TestCase):
    def setUp(self):
        import mcp_server
        self.server = mcp_server
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = pathlib.Path(tmp.name)
        self.enterContext(patch.object(mcp_server, "ROOT", root))
        self.enterContext(patch.object(mcp_server, "_data_cache", {}))
        self.remote = self.enterContext(patch("urllib.request.urlopen"))
        self.remote.side_effect = lambda *a, **kw: io.BytesIO(b'["remote"]')
        self.path = root / "data" / "constants.json"
        self.path.parent.mkdir()

    def load(self):
        return self.server.load_data("constants")

    def test_build_appears_after_remote_read(self):
        first = self.load()
        self.assertEqual(self.load(), first)
        self.path.write_text('["local"]')
        self.assertEqual(self.load(), (["local"], "local build (data/constants.json)"))
        self.remote.assert_called_once()

    def test_same_size_atomic_rebuild(self):
        self.path.write_text('["old"]')
        self.assertIs(self.load()[0], self.load()[0])
        replacement = self.path.with_suffix(".tmp")
        replacement.write_text('["new"]')
        replacement.replace(self.path)
        self.assertEqual(self.load()[0], ["new"])
        self.remote.assert_not_called()

    def test_broken_build_never_serves_previous_values(self):
        self.path.write_text("[]")
        self.load()
        self.path.write_text("{")
        with self.assertRaises(json.JSONDecodeError):
            self.load()
        self.path.write_text("[123]")
        self.assertEqual(self.load()[0], [123])
        self.remote.assert_not_called()

    def test_removed_build_returns_to_remote(self):
        self.path.write_text("[]")
        self.load()
        self.path.unlink()
        data, source = self.load()
        self.assertEqual(data, ["remote"])
        self.assertEqual(source, self.server.SITE + "/data/constants.json")

    def test_independent_inputs(self):
        self.path.write_text("[1]")
        first = self.load()
        self.assertEqual(self.server.load_data("open_targets")[0], ["remote"])
        self.assertIs(self.load()[0], first[0])
